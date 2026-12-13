//! Operator-symbol resolution and rewriting.
//!
//! This owns the three-rung ladder (local symbol binder, carrier designation,
//! compatibility fallback), its carrier probes, and the rewrite into an
//! ordinary named application. Designation storage remains in the trait
//! registry.

use heather_kernel::term::Type;
use heather_syntax::{Expr, ExprKind, OpFixity, Span};

use super::Carrier;
use crate::surface::{
    expression_left_leaf_is_numeral, expression_needs_numeral_carrier, is_shift,
    numeral_only_operator_tree, operator_carrier_leaf,
};
use crate::{Cx, Elaborator, OperatorFallbackUse, R, err, traits};
use crate::dispatch::Carriers;
use crate::dispatch::Casts;
use crate::app_unify::AppUnify;

/// Operator dispatch's part of the elaborator.
pub(crate) struct Operators<'e>(pub(crate) &'e Elaborator);

impl std::ops::Deref for Operators<'_> {
    type Target = Elaborator;
    fn deref(&self) -> &Elaborator {
        self.0
    }
}

impl Operators<'_> {
    // -- operator symbols ---------------------------------------------------

    /// The fixed name an operator symbol falls back to — the third rung of
    /// [`Self::resolve_op_name`] and the whole of what `+` meant before this
    /// round (docs/language/classes/operators-onto-classes-design.md §4).
    ///
    /// This table *is* the parser desugaring it replaced, moved from
    /// `Parser::infix_op`'s first column to the resolver's last stop. That is
    /// the growth invariant, and it is structural rather than audited: a file
    /// with no designation for a symbol runs exactly this.
    fn op_fallback(sym: &str, fixity: OpFixity) -> Option<&'static str> {
        if fixity != OpFixity::Infix {
            return None;
        }
        match sym {
            "+" => Some("add"),
            "*" => Some("mul"),
            "<=" => Some("Le"),
            // `Lt`, not `lt`: the row was written when nothing defined either
            // and the lowercase spelling was a guess. `std/nat` declares `Lt`
            // beside `Le`, and a relation is capitalized here for the same
            // reason `Le` is (issues/nat-order-kit.md, 2026-08-16).
            "<" => Some("Lt"),
            _ => None,
        }
    }

    /// §5.2's uniqueness rule, over the **symbol** namespace
    /// (docs/language/classes/operators-onto-classes-design.md §5.1–§5.2, as
    /// issues/binder-symbol-as-notation.md amends them): a declaration installs
    /// each spelling once, by any mix of constraint symbol slots and `as`.
    ///
    /// Only the symbol half needs a new check. `as` mints no identifier — the
    /// binder keeps the name it would have had, which is the whole design — so
    /// the identifier half is the parameter-list checks that were already
    /// there, unchanged.
    pub(crate) fn check_symbol_free(
        installed: &crate::spine::Spine<(String, String)>,
        sym: &str,
        span: Span,
    ) -> R<()> {
        let Some((_, prev)) = installed.iter().find(|(s, _)| s == sym) else {
            return Ok(());
        };
        // A constraint slot's binder is `#op∙@0_0` and unspellable, so it is
        // named by what wrote it rather than by the generated name.
        let by = match traits::op_index_symbol(prev) {
            Some(_) => format!("a constraint that named it (`<…: C({sym})>`)"),
            None => format!("`{prev} as {sym}`"),
        };
        err(
            format!(
                "`{sym}` is already this declaration's body spelling, installed by {by}: \
                 each spelling binds exactly one referent, so one declaration installs a \
                 symbol once — by a constraint's symbol slot or by `as`, not both \
                 (docs/language/classes/operators-onto-classes-design.md §5.1). Pick a second symbol, or \
                 drop one of the two spellings"
            ),
            span,
        )
    }
}

impl Elaborator {
    // The clause a diagnostic uses to say which of rung 2's two sources the
    // carrier came from (docs/language/classes/bare-symbol-checking-carrier-design.md §6).
    const FROM_OPERAND: &'static str = "the carrier of its left operand";
    const FROM_EXPECTED: &'static str = "the carrier this position expects";
}

impl Operators<'_> {
    /// The name an operator symbol means here — the three-rung ladder of
    /// docs/language/classes/operators-onto-classes-design.md §4, as
    /// docs/language/classes/bare-symbol-checking-carrier-design.md widens rung 2.
    ///
    /// `args` is the symbol's operand list, empty for a bare symbol between
    /// delimiters (`Monoid(+)`, `mconcat(++, xss)`). Rung 2 takes its carrier
    /// from the operand when there is one and from `expected` — the first
    /// domain of the type this **checking** position asks for — when there is
    /// not. Unapplied is not the same as carrier-less: in an *inference*
    /// position (`expected` is `None`) there is genuinely nothing to probe,
    /// and only rungs 1 and 3 can fire.
    fn resolve_op_name(
        &self,
        cx: &Cx,
        sym: &str,
        fixity: OpFixity,
        args: &[Expr],
        expected: Option<&Type>,
        span: Span,
    ) -> R<String> {
        // 1. A constraint binder that named the symbol. Innermost first, and
        //    before any type is looked at: inside `<A: Monoid(+)>` the `+` is
        //    the bound index and nothing else, at every carrier.
        //    Unless an operand is at a carrier of its own the binder is not
        //    at: inside `section<K: OrderedField(+, <=)>`, `a + 0 <= b` with
        //    `a, b: Rat` means `Rat`'s, which rung 2 finds
        //    (issues/section-symbols-capture-other-carriers.md).
        if fixity == OpFixity::Infix
            && let Some((_, n)) = cx.op_locals.iter_inner().find(|(s, _)| s == sym)
            && !self.binder_declines_operands(cx, n, sym, args, expected, span)
        {
            return Ok(n.clone());
        }
        // 2. The designation at the carrier — the operand's, or the one this
        //    position expects. Probed only when the symbol has designations at
        //    all, so a file that declares none pays one failed lookup in a
        //    usually-empty map and no inference.
        //
        //    A numeral-led operand keeps its existing expected-result hint;
        //    an ordinary call nested inside it may need that hint too. Without
        //    one, search for an inference-capable anchor under operator
        //    notation: `-(1 + a)` has the same anchor as `1 + a`.
        let mut uncovered_carrier = None;
        let has_desig = self.has_visible_designation_for(fixity, sym)
            || self.demand_with(|d, active, tac| d.has_designation_for(active, fixity, sym, tac));
        if has_desig {
            // A collection literal on the left has no carrier of its own
            // to propose either: `[BitVec::zero()] ++ xs` is `xs`'s `++`
            // (issues/surface-gaps-from-sha256-proof.md item 4).
            let flexible_left = args.first().is_some_and(|arg| {
                expression_left_leaf_is_numeral(arg)
                    || matches!(arg.kind, ExprKind::CollectionLit(_))
                    || expression_needs_numeral_carrier(arg, |leaf| AppUnify(self).is_checking_only(cx, leaf))
            });
            let expected_for_numeral = if flexible_left {
                expected
                    .and_then(|t| Carriers(self).carrier_of_ty(cx, t, span))
                    .filter(|h| {
                        if self.designated(sym, fixity, &h.key).is_some() {
                            return true;
                        }
                        let leaf = h.key.rsplit("::").next().unwrap_or(&h.key);
                        self.demand_with(|d, active, tac| {
                            d.check_designations(active, fixity, sym, Some(leaf), tac)
                        });
                        false
                    })
                    .map(|h| (h, Elaborator::FROM_EXPECTED))
            } else {
                None
            };
            let sibling_for_numeral = if flexible_left
                && expected_for_numeral.is_none()
                && !is_shift(sym)
            {
                args.iter()
                    .skip(1)
                    .filter(|arg| !expression_needs_numeral_carrier(arg, |leaf| {
                        AppUnify(self).is_checking_only(cx, leaf)
                    }))
                    .find_map(|arg| {
                        self.op_carrier_head(cx, sym, fixity, std::slice::from_ref(arg), span)
                            .filter(|h| {
                                if self.designated(sym, fixity, &h.key).is_some() {
                                    return true;
                                }
                                let leaf = h.key.rsplit("::").next().unwrap_or(&h.key);
                                self.demand_with(|d, active, tac| {
                                    d.check_designations(active, fixity, sym, Some(leaf), tac)
                                });
                                false
                            })
                    })
                    .map(|h| (h, "the carrier of its first non-numeral operand"))
            } else {
                None
            };
            // A numeral-led application checked at a section's carrier
            // (`1 - x`, `-1` at `K`): the numeral would otherwise propose
            // `Nat`, so the class's designation (rung 2b) is asked first.
            if flexible_left
                && expected_for_numeral.is_none()
                && sibling_for_numeral.is_none()
                && expected.is_some_and(|t| Carriers(self).is_local_carrier(cx, t, span))
            {
                if let Some(op) = self.designated_at_scope_class(cx, sym, fixity) {
                    return Ok(op);
                }
                self.demand_with(|d, active, tac| {
                    d.check_designations(active, fixity, sym, None, tac)
                });
            }
            let probed = if let Some(from_expected) = expected_for_numeral {
                Some(from_expected)
            } else if let Some(from_sibling) = sibling_for_numeral {
                Some(from_sibling)
            } else if args.is_empty() {
                expected
                    .and_then(|t| self.expected_carrier_head(cx, t, span))
                    .map(|h| (h, Elaborator::FROM_EXPECTED))
            } else {
                self.op_carrier_head(cx, sym, fixity, args, span)
                    .map(|h| (h, Elaborator::FROM_OPERAND))
            };
            if let Some((head, from)) = probed {
                // The carrier the probe found is a *declaration*, and the
                // table is keyed on declarations
                // (issues/designation-key-collides-across-modules.md): a file
                // that sees two `List`s asks about the one its operand
                // actually has, and the other module's `++` is not consulted.
                match self.visible_designation_lookup(sym, fixity, &head.key) {
                    traits::VisibleDesignation::One { op, owner } => {
                        self.record_import_designation(Some(&owner), sym, &head.key, &op);
                        if from == Elaborator::FROM_OPERAND {
                            self.warn_numeral_default(cx, sym, fixity, args, &op, span);
                        }
                        return Ok(op);
                    }
                    traits::VisibleDesignation::Ambiguous(choices) => {
                        let rendered: Vec<String> = choices
                            .iter()
                            .map(|(owner, op)| {
                                format!(
                                    "`{}` (`{}`)",
                                    crate::names::surface_module_name(owner),
                                    crate::names::display_key(op),
                                )
                            })
                            .collect();
                        return err(
                            format!(
                                "ambiguous designation for `{sym}` at `{}`: multiple visible \
                                 modules designate it ({}); suppress unwanted ones with \
                                 `import <module> hiding designations;`",
                                head.written,
                                rendered.join(", "),
                            ),
                            span,
                        );
                    }
                    traits::VisibleDesignation::None => {}
                }
                let leaf = head.key.rsplit("::").next().unwrap_or(&head.key);
                self.demand_with(|d, active, tac| {
                    d.check_designations(active, fixity, sym, Some(leaf), tac)
                });
                uncovered_carrier = Some((head, from));
            } else if !args.is_empty() {
                if let Some(op) = self.designated_at_scope_class(cx, sym, fixity) {
                    // 2b. No nominal carrier — the operand is at a section's type
                    //     parameter — so the designation is the one at the class
                    //     of a dictionary in scope (`designation postfix ⁻¹ at
                    //     OrderedField := OrderedField::inv`). The operation is
                    //     emitted bare like any designated one, so its own
                    //     dictionary is resolved at the operand's carrier
                    //     (docs/library/division-design.md §6).
                    return Ok(op);
                }
                self.demand_with(|d, active, tac| {
                    d.check_designations(active, fixity, sym, None, tac)
                });
            }
        }
        // 3. The symbol's fallback name, resolved as it always was. `&&`,
        //    `||` and `++` have no entry — they postdate the parser's fixed table, so
        //    there is no old desugaring for the growth invariant to preserve
        //    (issues/bool-operator-designations.md) — and refuse like a
        //    fallback whose name is missing, not like a symbol outside the
        //    grammar.
        let fb = Self::op_fallback(sym, fixity);
        if let Some(fb) = fb
            && (self.lookup_global(fb).is_some()
                || self.ctor_of(fb).is_some()
                || cx.names.iter_inner().any(|n| n == fb)
                || cx.aliases.iter_inner().any(|a| a.name == fb))
        {
            if let Some((head, from)) = &uncovered_carrier {
                let note = format!(
                    "`{sym}` has no designation at `{}` ({from}), so it used its \
                     fallback name `{fb}`",
                    head.written
                );
                let mut notes = self.attempt.op_fallback_notes.borrow_mut();
                if !notes.contains(&note) {
                    notes.push(note);
                }
                let mut uses = self.attempt.op_fallback_uses.borrow_mut();
                if !uses.iter().any(|u| u.span == span) {
                    uses.push(OperatorFallbackUse {
                        symbol: sym.into(),
                        fallback: fb.into(),
                        carrier: head.written.clone(),
                        from,
                        span,
                    });
                }
            }
            return Ok(fb.to_string());
        }
        // No carrier was found because the left operand does not elaborate
        // at all (an unbound method in it, a missing import): its own
        // refusal is the one the writer can act on, and "no designation
        // covers this carrier" would hide it behind a symbol that was never
        // the problem.
        // An operand that only checks (a collection literal, `refl`) fails
        // to infer by design: the carrier is what is missing there, and the
        // message below says so.
        if uncovered_carrier.is_none()
            && let Some(first) = args.first()
            && !matches!(first.kind, ExprKind::CollectionLit(_))
            && !AppUnify(self).is_checking_only(cx, first)
            && let Err(refusal @ crate::ElabError::Elab { .. }) = self.probe(|| self.elab_infer(cx, first).map(|_| ()))
        {
            return Err(refusal);
        }
        // The same for an element of a collection-literal operand: `[get(b)]
        // ++ [b]` with `get` unbound is that name's refusal, not a missing
        // carrier (issues/list-literal-left-of-append.md, 2026-10-26).
        if uncovered_carrier.is_none() {
            for arg in args {
                let ExprKind::CollectionLit(items) = &arg.kind else { continue };
                for item in items {
                    if AppUnify(self).is_checking_only(cx, item) {
                        continue;
                    }
                    if let Err(refusal @ crate::ElabError::Elab { .. }) =
                        self.probe(|| self.elab_infer(cx, item).map(|_| ()))
                    {
                        return Err(refusal);
                    }
                }
            }
        }
        // Every operand a collection literal, and nothing expected: no
        // operand names a container, and `[…]` is checking-only, so which
        // designation is meant is the writer's to say. Deliberately not
        // guessed (a negative control pins it): `List` is not the only
        // carrier a literal can build.
        let all_literals = !args.is_empty()
            && args.iter().all(|a| matches!(a.kind, ExprKind::CollectionLit(_)));
        // Reporting "unbound name `add`" would name something the writer
        // never typed. Say what *was* typed, and what would have to be
        // true for it to mean something.
        let known = self
            .visible_designations_for(fixity, sym)
            .into_iter()
            // The *written* carrier, not the key: this line tells a reader
            // where the symbol does mean something, and `list::List` is the
            // registry's name for it, not theirs
            // (issues/diagnostics-name-the-written-form.md).
            .map(|(carrier, op)| format!("`{carrier}` (`{op}`)"))
            .collect::<Vec<_>>();
        // The carrier rung 2 tried, where it got one from either source. Naming
        // it is the difference between "covers this carrier" — which names no
        // carrier at all — and a sentence the reader can check against the
        // table (docs/language/classes/bare-symbol-checking-carrier-design.md §6).
        let designation_form = match fixity {
            OpFixity::Prefix => format!("designation prefix {sym} at …"),
            OpFixity::Postfix => format!("designation postfix {sym} at …"),
            OpFixity::Infix => format!("designation {sym} at …"),
        };
        let tried = match &uncovered_carrier {
            Some((head, from)) => {
                format!(
                    "nothing designates `{sym}` at `{}` — {from} —",
                    head.written
                )
            }
            None => format!("no `{designation_form}` covers this carrier,"),
        };
        let binder_clause = if fixity == OpFixity::Infix {
            format!("no constraint binder named it (`<A: Monoid({sym})>`), ")
        } else {
            String::new()
        };
        err(
            format!(
                "`{sym}` has no meaning here: {binder_clause}{tried} and {}. {}",
                match fb {
                    Some(fb) => format!("its fallback name `{fb}` is not in scope"),
                    None => format!("`{sym}` has no fallback name"),
                },
                if known.is_empty() {
                    format!("`{sym}` designates nothing anywhere in this program")
                } else {
                    format!("`{sym}` designates something at {}", known.join(", "))
                }
            ) + if all_literals {
                ". Every operand is a collection literal, which names no container until it \
                 is checked against one: give one operand its type (`([…]: List<T>)`) or \
                 state the expected type of the whole"
            } else {
                ""
            },
            span,
        )
    }

    /// The numeral default chose this operator's carrier: every operand is a
    /// numeral or a numeral-only operator tree, no checking position or
    /// sibling supplied a carrier, and rung 2 took the first numeral's `Nat`
    /// (issues/all-numeral-relations-default-to-nat.md). That is silent and
    /// usually right — `2 + 3 = 5` means `Nat` — so it is said only where it
    /// is likely a mistake: the symbol is designated at another carrier too,
    /// and the result is a **relation** (`0 < 1` states `Nat`'s order, and a
    /// `Rat` instance field would still accept it by computation) or a `/`
    /// whose `Nat` quotient truncates (`1 / 2` is `0`). A warning, not a
    /// refusal: the library states `Nat` facts this way on purpose
    /// (docs/language/carrier-directed-numerals-design.md, 2026-12-01).
    fn warn_numeral_default(
        &self,
        cx: &Cx,
        sym: &str,
        fixity: OpFixity,
        args: &[Expr],
        op: &str,
        span: Span,
    ) {
        let numeral_only = |a: &Expr| {
            matches!(a.kind, ExprKind::Num(_)) || numeral_only_operator_tree(a)
        };
        if fixity != OpFixity::Infix || args.len() != 2 || !args.iter().all(numeral_only) {
            return;
        }
        let others: Vec<String> = self
            .visible_designations_for(fixity, sym)
            .into_iter()
            .filter(|(_, other)| other != op)
            .map(|(carrier, _)| format!("`{carrier}`"))
            .collect();
        if others.is_empty() {
            return;
        }
        let written = format!(
            "{} {sym} {}",
            traits::render_expr(&args[0]),
            traits::render_expr(&args[1])
        );
        let truncates = sym == "/"
            && match (&args[0].kind, &args[1].kind) {
                (ExprKind::Num(a), ExprKind::Num(b)) => a
                    .as_u128()
                    .zip(b.as_u128())
                    .is_some_and(|(a, b)| b != 0 && a % b != 0),
                _ => false,
            };
        let what = if truncates {
            "a `Nat` division, which truncates"
        } else if self.op_states_a_relation(cx, op, span) {
            "a `Nat` relation"
        } else {
            return;
        };
        let first = &args[0];
        self.emit_lint(
            crate::Lint::NumeralDefaultCarrier,
            format!(
                "`{written}` has only numeral operands, so the numeral default reads it at \
                 `Nat` (`{op}`): {what}. `{sym}` is also designated at {}; to mean one of \
                 those, give an operand its carrier (`({}: T) {sym} …`) or name the \
                 operation; to keep `Nat`, write `({}: Nat) {sym} …`",
                others.join(", "),
                traits::render_expr(first),
                traits::render_expr(first),
            ),
            span,
        );
    }

    /// Is the global `op` a relation — does its type end in a universe after
    /// its parameters (`Nat::Lt : Nat → Nat → Type`)? Read structurally, so
    /// a codomain spelled through a definition answers `false`, which only
    /// withholds a warning.
    fn op_states_a_relation(&self, cx: &Cx, op: &str, span: Span) -> bool {
        self.probe(|| {
            let var = Expr { kind: ExprKind::Var(op.into()), span };
            let (_, mut ty, _) = self.elab_infer(cx, &var).ok()?;
            loop {
                match ty {
                    Type::Pi { cod, .. } => ty = (*cod).clone(),
                    Type::Ty(_) => return Some(true),
                    _ => return Some(false),
                }
            }
        })
        .unwrap_or(false)
    }

    /// Does rung 1's binder `binder` decline these operands — are they at a
    /// nominal carrier the binder's operation is not at? A bare symbol in a
    /// checking position is asked the same of the carrier `expected` names.
    ///
    /// The binder's carrier is the first domain of its type (`K` for
    /// `#op+@0_3 : K -> K -> K`); the operands' is the first
    /// inference-capable non-numeral leaf of their operator trees, probed as
    /// rung 2 probes (docs/language/classes/operators-onto-classes-design.md §4.1). The binder
    /// keeps the symbol whenever either is unknown: an operand that does not
    /// infer, or a numeral-only one (`0 + 1` inside the section is `K`'s, as
    /// before), or an operand at a type with no nominal head, which is the
    /// generic code the binder exists for. Only a symbol designated somewhere
    /// is asked, because only then can rung 2 give the operands a meaning of
    /// their own, so a file declaring no designation pays nothing.
    fn binder_declines_operands(
        &self,
        cx: &Cx,
        binder: &str,
        sym: &str,
        args: &[Expr],
        expected: Option<&Type>,
        span: Span,
    ) -> bool {
        let has_desig = self.has_visible_designation_for(OpFixity::Infix, sym)
            || self.demand_with(|d, active, tac| {
                d.has_designation_for(active, OpFixity::Infix, sym, tac)
            });
        if !has_desig {
            return false;
        }
        // A shift's count is not at the carrier (`x << 2`).
        let operands = if is_shift(sym) { &args[..1] } else { args };
        let mut found: Option<Option<Carrier>> = None;
        // Bare, the carrier is the first domain of the type this checking
        // position asks for, rung 2's second source: `OrderedRingHom<Rat,
        // K>(map, ≈, …)` passes `Rat`'s `≈` where `Rat → Rat → Type` is
        // expected (issues/constraint-indices-from-carrier-designations.md).
        if args.is_empty() {
            found = Some(expected.and_then(|t| self.expected_carrier_head(cx, t, span)));
        }
        for arg in operands {
            operator_carrier_leaf(arg, |leaf| {
                if AppUnify(self).is_checking_only(cx, leaf) {
                    return true;
                }
                match self.probe(|| {
                    let (_, ty, _) = self.elab_infer(cx, leaf).ok()?;
                    Some(Carriers(self).carrier_of_ty(cx, &ty, span))
                }) {
                    Some(carrier) => {
                        found = Some(carrier);
                        false
                    }
                    None => true,
                }
            });
            if found.is_some() {
                break;
            }
        }
        let Some(Some(operand)) = found else {
            return false;
        };
        let binder_carrier = self.probe(|| {
            let var = Expr {
                kind: ExprKind::Var(binder.into()),
                span,
            };
            let (_, ty, _) = self.elab_infer(cx, &var).ok()?;
            let Type::Pi { dom, .. } = self.whnf(cx, &ty, span).ok()? else {
                return None;
            };
            Some(Carriers(self).carrier_of_ty(cx, &dom, span))
        });
        match binder_carrier {
            None => false,
            Some(None) => true,
            Some(Some(at)) => at.key != operand.key,
        }
    }

    /// Rung 2b: the operation `sym` designates at the class of a dictionary
    /// in scope, innermost first, or else at one of its untagged ancestors
    /// (`-` is designated at `Ring` and at `OrderedAddGroup`, and reaches a
    /// section over `OrderedField` through either; a tagged parent, such as
    /// a ring's `multiplicative` monoid, is another operation's structure
    /// and is not asked). Only asked when the operand has no nominal carrier,
    /// so a carrier's own designation always wins; a scope with no class
    /// dictionary pays one tag read per binder.
    pub(crate) fn designated_at_scope_class(&self, cx: &Cx, sym: &str, fixity: OpFixity) -> Option<String> {
        for pos in (0..cx.names.len()).rev() {
            let (_, ty, _) = self.local(cx, pos);
            let Some(ind) = self.tag_of(&ty) else { continue };
            if !ind.is_record {
                continue;
            }
            let ckey = crate::names::qkey(&ind.scope.module, &ind.name);
            let Some(class) = self.traits.class(&ckey) else { continue };
            if let traits::VisibleDesignation::One { op, owner } =
                self.visible_designation_lookup(sym, fixity, &ckey)
            {
                self.record_import_designation(Some(&owner), sym, &ckey, &op);
                return Some(op);
            }
            let inherited = class
                .ancestors
                .iter()
                .filter(|a| a.path.is_empty())
                .filter_map(|a| self.key_of(&a.name))
                .find_map(|akey| {
                    let traits::VisibleDesignation::One { op, owner } =
                        self.visible_designation_lookup(sym, fixity, &akey)
                    else {
                        return None;
                    };
                    Some((akey, op, owner))
                });
            if let Some((akey, op, owner)) = inherited {
                self.record_import_designation(Some(&owner), sym, &akey, &op);
                return Some(op);
            }
        }
        None
    }

    /// The head of the carrier an operator application is at — rung 2's probe
    /// (docs/language/classes/operators-onto-classes-design.md §4.1).
    ///
    /// Two rules, both load-bearing. It searches the operand's operator tree
    /// for one inference-capable non-numeral leaf (skipping checking-only
    /// calls, with a numeral as the default). It probes leaves, never entire
    /// operator prefixes: naively inferring `args[0]` would re-infer the whole
    /// prefix at every rung and cost 2^d on a chain
    /// of length d, where the syntax search costs d. It is a **proposal, never a
    /// decision**: a leaf that does not infer, or a head with no entry, falls
    /// through to the fallback rung, so a mis-probe costs a rung and never a
    /// wrong term. Each probe is an [`Elaborator::probe`], so goals and
    /// diagnostics cannot leak from a failed candidate, including an indirect
    /// checking-only call.
    fn op_carrier_head(&self, cx: &Cx, sym: &str, fixity: OpFixity, args: &[Expr], span: Span) -> Option<Carrier> {
        let mut carrier = None;
        // An operand that fails to infer only because a tactic in it (a
        // parameter's default search) wants a goal slot this attempt has not
        // reserved has a type on the next attempt. The probe's rollback
        // forgets the request, so it is made again outside it: the
        // declaration then restarts instead of reporting an operator with no
        // carrier (issues/operator-on-call-with-defaulted-argument.md).
        //
        // So is one whose proof a search under a plain `if` could not find
        // because it reads the arm's test only once the match asks for its
        // equation (`dst.at(i) + …` under `if i < dst.len()`, `at`'s `h :=
        // infer`): the search records that it wanted the equation, the
        // rollback forgets that too, and it is recorded again outside, so the
        // match is elaborated again as its convoy and the probe finds the
        // bound there (issues/operator-on-proven-list-read-no-carrier.md).
        let mut wanted = 0;
        let mut wanted_eqs: Vec<u32> = Vec::new();
        let leaf = operator_carrier_leaf(args.first()?, |leaf| {
            if AppUnify(self).is_checking_only(cx, leaf) {
                return true;
            }
            let Some(found) = self.probe(|| {
                let Ok((_, ty, lvl)) = self.elab_infer(cx, leaf) else {
                    wanted = self.attempt.goal_arena.requested_base().max(wanted);
                    wanted_eqs.extend(self.attempt.match_eq_wanted.borrow().iter().copied());
                    return None;
                };
                let carrier = Carriers(self).carrier_of_ty(cx, &ty, span);
                // If the operand is `When<T, P>` and the operator has no
                // designation on `When`, pick `T`'s carrier so Stage 5 coercion
                // can unwrap `When<T, P>` to `T` via `known` (`m[k] + 1`).
                let carrier = match carrier {
                    Some(ref c) if self.designated(sym, fixity, &c.key).is_none() => {
                        match crate::tested::Tested(self).value_type_of_when(cx, &ty, &lvl) {
                            Some(inner) => Carriers(self).carrier_of_ty(cx, &inner, span).or(carrier),
                            None => carrier,
                        }
                    }
                    other => other,
                };
                Some(carrier)
            }) else {
                self.attempt.goal_arena.request_base(wanted);
                let mut kept = self.attempt.match_eq_wanted.borrow_mut();
                for id in wanted_eqs.drain(..) {
                    if !kept.contains(&id) {
                        kept.push(id);
                    }
                }
                return true;
            };
            carrier = found;
            false
        });
        if matches!(leaf.kind, ExprKind::Num(_)) {
            return Carriers(self).carrier_of_ty(cx, &Type::Nat, span);
        }
        if carrier.is_some() {
            return carrier;
        }
        // No leaf infers outright. A call deferred only for a **result-only
        // implicit** can still infer ([`Self::deferral_can_fall_back`]), and
        // its type is then the operand's carrier: `MonoidRel::range(+, n, f)`
        // (the `∑` binder's desugaring) holds its relation index only in its
        // dictionary, yet infers to `f`'s codomain. Second, so an operand that
        // infers outright still decides first.
        operator_carrier_leaf(args.first()?, |leaf| {
            if !AppUnify(self).deferral_can_fall_back(cx, leaf) {
                return true;
            }
            let Some(found) = self.probe(|| {
                let (_, ty, _) = self.elab_infer(cx, leaf).ok()?;
                Some(Carriers(self).carrier_of_ty(cx, &ty, span))
            }) else {
                return true;
            };
            carrier = found;
            carrier.is_none()
        });
        carrier
    }

    /// The head of the carrier a **checking position** is asking for — rung
    /// 2's second source (docs/language/classes/bare-symbol-checking-carrier-design.md §3, §4).
    ///
    /// The expected type's **first domain**, which is where the left operand
    /// would have sat: at `A -> A -> A` with `A := List<B>` it is `List`. That
    /// is the same fact `op_carrier_head` gets by inferring an operand,
    /// arriving from the other side — and it costs no inference at all, since
    /// there is no operand to infer.
    ///
    /// A proposal like its applied twin, and declining is cheap: an expected
    /// type that is no `Π`, or a domain with no nominal head — a variable, a
    /// meta, `Type` — answers `None` through `type_namespace`, so a domain
    /// that still mentions an implicit needs no separate meta test, and the
    /// ladder simply goes on to the fallback rung.
    fn expected_carrier_head(&self, cx: &Cx, expected: &Type, span: Span) -> Option<Carrier> {
        let Type::Pi { dom, .. } = self.whnf(cx, expected, span).ok()? else {
            return None;
        };
        Carriers(self).carrier_of_ty(cx, &dom, span)
    }

    /// An operator symbol, bare or applied, rewritten to the ordinary
    /// application it means. `None` for every expression that is not one,
    /// which is every expression written before this round.
    ///
    /// A *rewrite* and not an elaboration arm on purpose: everything
    /// downstream — checking position, implicit insertion, spilling, the
    /// call diagnostics — is the path a written name already takes, and a
    /// symbol earns none of it separately. That is also what makes rung 2's
    /// checking-position source free of a second lesson: the name it produces
    /// is *checked* against `expected`, so a generic `append` gets its element
    /// type from the same domain the carrier came from
    /// (docs/language/classes/operators-onto-classes-design.md §12.2).
    ///
    /// `expected` is the checking position's type where there is one, and
    /// `None` at the two inference sites.
    pub(crate) fn op_rewrite(&self, cx: &Cx, e: &Expr, expected: Option<&Type>) -> R<Option<Expr>> {
        if let Some(cast) = Casts(self).cast_rewrite(cx, e, expected)? {
            return Ok(Some(cast));
        }
        let (sym, args, explicit, goal_oriented) = match &e.kind {
            ExprKind::OpSymbol { symbol, fixity } => ((symbol, fixity), None, false, false),
            ExprKind::App {
                head,
                args,
                named,
                explicit,
                goal_oriented,
            } => match &head.kind {
                // An operator application carries the named arguments it was
                // written with — `a.op(x := 1)` reaches here after `.`
                // resolution — so the rewrite preserves them rather than
                // rewriting them away.
                ExprKind::OpSymbol { symbol, fixity } => (
                    (symbol, fixity),
                    Some((args, named)),
                    *explicit,
                    *goal_oriented,
                ),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let name = self.resolve_op_name(
            cx,
            sym.0,
            *sym.1,
            args.map_or(&[][..], |(a, _)| a),
            expected,
            e.span,
        )?;
        let head = Expr {
            kind: ExprKind::Var(name),
            span: e.span,
        };
        Ok(Some(match args {
            None => head,
            Some((args, named)) => Expr {
                kind: ExprKind::App {
                    head: Box::new(head),
                    args: args.clone(),
                    named: named.clone(),
                    explicit,
                    goal_oriented,
                },
                span: e.span,
            },
        }))
    }

    /// A **bare** operator symbol whose meaning only a carrier can settle —
    /// the gate on [`AppUnify::is_checking_only`]'s new arm
    /// (docs/language/classes/bare-symbol-checking-carrier-design.md §4.3).
    ///
    /// Two conjuncts, both load-bearing.
    ///
    /// Rung 1 first, so a symbol this declaration's own binder named is never
    /// deferred: `sum_all`'s `mconcat(+, xs)` resolves without looking at a
    /// type and elaborates through exactly the code it did before.
    ///
    /// And the symbol must be designated *somewhere*, which is the growth
    /// invariant's guard and the very guard rung 2 already carries. Without it
    /// a file that declares no designation for a symbol would stop inferring
    /// it by the fallback — and the fallback's own type is sometimes what
    /// teaches the call its carrier — so a program written before this round
    /// could start refusing. With it, such a file runs byte-identical code.
    pub(crate) fn symbol_needs_a_carrier(&self, cx: &Cx, sym: &str, fixity: OpFixity) -> bool {
        (fixity != OpFixity::Infix || !cx.op_locals.iter_inner().any(|(s, _)| s == sym))
            && self.has_visible_designation_for(fixity, sym)
    }
}
