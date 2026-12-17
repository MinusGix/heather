//! Registered source lints.
//!
//! A lint is identified here, run over the written AST after its owning item
//! has elaborated successfully, and emitted through the ordinary warning
//! channel. Keeping the registry separate from elaboration is what lets a
//! source-style rule be added without burying another condition in a typing
//! path. Semantic lints may still be raised where their analysis lives, but
//! use the same [`Lint`] identity.

use heather_syntax::lexer::{Tok, TokKind, lex};
use heather_syntax::{
    Block, ClassRef, DatareprBody, Decl, DeclKind, Expr, ExprKind, FieldDecl, InstanceBody, Item,
    MatchForm, Param, Span, Stmt, Ty, TyKind,
};

/// Which project-specific source conventions should accompany the general
/// correctness and readability lints. The default profile deliberately says
/// nothing about whether a downstream project prefers ASCII or Unicode.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub enum LintProfile {
    #[default]
    Default,
    Stdlib,
}

/// Stable identity of a non-fatal lint diagnostic.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Lint {
    /// A written pattern arm has no constructor cases left to reach it.
    UnreachableMatchArm,
    /// `λ x h => (match x as … { … })(h)` can usually put the match in
    /// checking position by moving `h` into its result.
    MatchFunctionApplication,
    /// Heather's own library uses the canonical mathematical spellings.
    StdlibUnicodeSpelling,
    /// Consecutive calls of a directly named function can use one argument list.
    NestedCall,
    /// A constructor-pattern binder is named but not read by its arm.
    UnusedPatternBinder,
    /// Written notation selected a compatibility basename after missing a designation.
    OperatorFallback,
    /// An explicit match motive can be omitted in its checking position.
    /// Review-mode only (`Elaborator::set_review_lints`, `heather check
    /// --review`): its recognizer is a second elaboration plus a kernel check
    /// of every written motive.
    RedundantMatchMotive,
    /// A finite `Cons`/`Nil` construction can use `[…]`.
    ManualListConstruction,
    /// A `fn`'s recursive `match` reads its own parameter, so the `fn` is
    /// compiled by measure (issues/fn-recursion-means-the-function.md).
    RecursionByMeasure,
    /// A structural `fn` whose meaning check could not be settled (out of
    /// fuel, or a body the restatement does not reproduce), or, with the
    /// check turned off, one that does not unfold to its source
    /// (issues/recursion-meaning-check.md; with the check on, that is a
    /// refusal). Review-mode only.
    RecursionMeaning,
    /// A decimal literal at a carrier that does not hold its value exactly
    /// (`0.1` at a binary float), decided by the carrier's `DecimalLiteral`
    /// instance (docs/library/floating-point-design.md §15).
    InexactLiteral,
    /// What a tactic says about a run that succeeded (`tactic::say`): an
    /// account a reader acts on, such as the lemmas `grind_report` used.
    TacticReport,
    /// A relation (or a truncating `/`) whose operands are all numerals, read
    /// at `Nat` by the numeral default while the symbol is designated at
    /// other carriers too (issues/all-numeral-relations-default-to-nat.md).
    NumeralDefaultCarrier,
    /// `false_elim(absurd(e))` is redundant because `absurd(e)` checks at any
    /// expected type directly.
    RedundantFalseElim,
    /// Nested call-form `rewrite(h1, rewrite(h2, e))` can be flattened into
    /// one `rewrite(h1, h2, e)`.
    NestedRewrite,
    /// A non-dependent `j(proof, λ x _ => P, case)` transport in checking
    /// position can be written with `rewrite(…, case)` without spelling a
    /// motive. Review-mode only (`heather check --review`).
    JRewrite,
    /// `cong_fn(λ x => C[x], h)` in checking position can be written `cong(h)`
    /// without spelling the context lambda. Review-mode only (`heather check --review`).
    RedundantCongFn,
    /// Trivial equality combinator (`trans(refl, h)`, `trans(h, refl)`,
    /// `sym(sym(h))`, `sym(refl)`, `rewrite(refl, e)`).
    RedundantEqCombinator,
    /// An immediately-applied convoy `(match e as λ … { … })(args)` that checks
    /// directly as a plain `match` (or `match h: e` for `refl`) without an
    /// explicit motive. Review-mode only (`heather check --review`).
    RedundantMatchConvoy,
    /// An `import` (or selected name in `import m::{…}`) that makes no semantic
    /// contribution to the module (`issues/lint-unused-imports.md`).
    UnusedImport,
}

impl Lint {
    /// Every lint, in declaration order: the codes `heather explain` and
    /// `heather help --json` list (`lint/<name>`).
    pub const ALL: &'static [Lint] = &[
        Self::UnreachableMatchArm,
        Self::MatchFunctionApplication,
        Self::StdlibUnicodeSpelling,
        Self::NestedCall,
        Self::UnusedPatternBinder,
        Self::OperatorFallback,
        Self::RedundantMatchMotive,
        Self::ManualListConstruction,
        Self::RecursionByMeasure,
        Self::RecursionMeaning,
        Self::InexactLiteral,
        Self::TacticReport,
        Self::NumeralDefaultCarrier,
        Self::RedundantFalseElim,
        Self::NestedRewrite,
        Self::JRewrite,
        Self::RedundantCongFn,
        Self::RedundantEqCombinator,
        Self::RedundantMatchConvoy,
        Self::UnusedImport,
    ];

    /// Stable kebab-case name for diagnostics, tests, and future allow/deny
    /// configuration. Adding configuration does not have to parse messages.
    pub fn name(self) -> &'static str {
        match self {
            Self::UnreachableMatchArm => "unreachable-match-arm",
            Self::MatchFunctionApplication => "match-function-application",
            Self::StdlibUnicodeSpelling => "stdlib-unicode-spelling",
            Self::NestedCall => "nested-call",
            Self::UnusedPatternBinder => "unused-pattern-binder",
            Self::OperatorFallback => "operator-fallback",
            Self::RedundantMatchMotive => "redundant-match-motive",
            Self::ManualListConstruction => "manual-list-construction",
            Self::RecursionByMeasure => "recursion-by-measure",
            Self::RecursionMeaning => "recursion-meaning",
            Self::InexactLiteral => "inexact-literal",
            Self::TacticReport => "tactic-report",
            Self::NumeralDefaultCarrier => "numeral-default-carrier",
            Self::RedundantFalseElim => "redundant-false-elim",
            Self::NestedRewrite => "nested-rewrite",
            Self::JRewrite => "j-rewrite",
            Self::RedundantCongFn => "redundant-cong-fn",
            Self::RedundantEqCombinator => "redundant-eq-combinator",
            Self::RedundantMatchConvoy => "redundant-match-convoy",
            Self::UnusedImport => "unused-import",
        }
    }

    /// True for lints that run only under `heather check --review`.
    pub fn is_review_only(self) -> bool {
        matches!(
            self,
            Self::RedundantMatchMotive
                | Self::RecursionMeaning
                | Self::JRewrite
                | Self::RedundantCongFn
                | Self::RedundantMatchConvoy
        )
    }
}

/// Verified rewrite shape for a `Lint::JRewrite` finding.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct JRewritePlan {
    /// Number of nested non-dependent `j(…)` layers consumed (`>= 1`).
    pub depth: usize,
    /// `false` = checking goal form `rewrite(eq₁, …, body)`;
    /// `true` = hypothesis form `rewrite(pₙ, …, p₁, in := body)`.
    pub use_in: bool,
}

fn is_non_dependent_j_motive(motive: &Expr) -> bool {
    match &motive.kind {
        ExprKind::Lam { binders, body } if binders.len() == 2 => {
            binders[1].name == "_" || !mentions_binder(body, &binders[1].name)
        }
        ExprKind::Lam { binders, body } if binders.len() == 1 => matches!(
            &body.kind,
            ExprKind::Lam { binders: inner, body: inner_body }
                if inner.len() == 1
                    && (inner[0].name == "_" || !mentions_binder(inner_body, &inner[0].name))
        ),
        _ => false,
    }
}

/// Peel a maximal nested chain of non-dependent `j(p₁, λ x₁ _ => P₁, j(p₂, …, tail))`
/// calls, returning each layer's `(proof, j_span, case_expr)` outermost-first.
/// Returns `None` if `e` is not a non-dependent `j(…)`.
pub(crate) fn peel_non_dependent_j_chain(e: &Expr) -> Option<Vec<(&Expr, Span, &Expr)>> {
    let mut steps = Vec::new();
    let mut cur = e;
    while let ExprKind::J { proof, motive, case } = &cur.kind
        && is_non_dependent_j_motive(motive)
    {
        steps.push((proof.as_ref(), cur.span, case.as_ref()));
        cur = case;
    }
    if steps.is_empty() {
        None
    } else {
        Some(steps)
    }
}

/// Build the checking-position candidate `rewrite(eq₁, …, eqₙ, tail)` from a
/// non-dependent `j`-chain, peeling `sym(…)` on each proof argument when `sym`
/// is not locally shadowed.
pub(crate) fn build_j_rewrite_goal_candidate(
    span: Span,
    proofs: &[&Expr],
    tail: &Expr,
    sym_local: bool,
) -> Option<Expr> {
    if sym_local {
        return None;
    }
    let mut args = Vec::with_capacity(proofs.len() + 1);
    for proof in proofs {
        let eq_arg = match &proof.kind {
            ExprKind::App { head, args, named, explicit: false, .. }
                if named.is_empty()
                    && args.len() == 1
                    && matches!(&head.kind, ExprKind::Var(n) if n == "sym") =>
            {
                args[0].clone()
            }
            _ => Expr {
                kind: ExprKind::App {
                    head: Box::new(Expr { kind: ExprKind::Var("sym".into()), span: proof.span }),
                    args: vec![(*proof).clone()],
                    named: Vec::new(),
                    explicit: false,
                    goal_oriented: false,
                },
                span: proof.span,
            },
        };
        args.push(eq_arg);
    }
    args.push(tail.clone());
    Some(Expr {
        kind: ExprKind::App {
            head: Box::new(Expr { kind: ExprKind::Var("rewrite".into()), span }),
            args,
            named: Vec::new(),
            explicit: false,
            goal_oriented: false,
        },
        span,
    })
}

/// Build the hypothesis-transport candidate `rewrite(pₙ, …, p₁, in := tail)`
/// from a non-dependent `j`-chain (innermost proof applied first).
pub(crate) fn build_j_rewrite_in_candidate(span: Span, proofs: &[&Expr], tail: &Expr) -> Expr {
    let args = proofs.iter().rev().map(|p| (*p).clone()).collect();
    Expr {
        kind: ExprKind::App {
            head: Box::new(Expr { kind: ExprKind::Var("rewrite".into()), span }),
            args,
            named: vec![heather_syntax::NamedArg {
                name: "in".into(),
                name_span: span,
                expr: tail.clone(),
                span: tail.span,
            }],
            explicit: false,
            goal_oriented: false,
        },
        span,
    }
}

pub(crate) struct Finding {
    pub lint: Lint,
    pub msg: String,
    pub span: heather_syntax::Span,
    pub fix: Option<crate::LintFix>,
}

/// Lexed once per file and shared by every lint and successfully elaborated
/// item in it. Source lints should not each invent a comment/string scanner.
pub(crate) struct Source<'a> {
    text: &'a str,
    toks: SourceTokens<'a>,
    profile: LintProfile,
}

// A resumed pass may need lints in only one file of the closure.
struct SourceTokens<'a>(&'a str, std::sync::OnceLock<Vec<Tok>>);

impl std::ops::Deref for SourceTokens<'_> {
    type Target = [Tok];

    fn deref(&self) -> &[Tok] {
        self.1.get_or_init(|| lex(self.0).expect("parsed source must lex"))
    }
}

impl<'a> Source<'a> {
    pub fn new(text: &'a str, profile: LintProfile) -> Self {
        Self { text, toks: SourceTokens(text, Default::default()), profile }
    }

    fn written(&self, span: Span) -> &'a str {
        &self.text[span.start..span.end]
    }

    fn slice(&self, span: Span) -> Option<&'a str> {
        self.text.get(span.start..span.end)
    }

    /// True if a gap strictly outside child expression spans contains a line
    /// or block comment. Used to withhold autofixes that would drop comments.
    fn has_comment(&self, start: usize, end: usize) -> bool {
        let Some(gap) = self.text.get(start..end) else { return true };
        gap.contains("//") || gap.contains("/*")
    }

    /// Exact source spans of the positional arguments in a parenthesized call
    /// `f(a0, a1, …)` spanning `call_span`, preserving any outer parentheses
    /// that the parser strips from an expression's own `Span` (such as
    /// `(q * d).foo()`).
    fn call_arg_spans(&self, call_span: Span, head_end: usize, args: &[&Expr]) -> Option<Vec<Span>> {
        if args.is_empty() {
            return Some(Vec::new());
        }
        let lparen_idx = self.toks.partition_point(|t| t.span.start < head_end);
        let lparen = self.toks.get(lparen_idx)?;
        if !matches!(lparen.kind, TokKind::LParen) || lparen.span.end > call_span.end {
            return None;
        }
        let rparen_idx = self
            .toks
            .binary_search_by_key(&call_span.end, |t| t.span.end)
            .ok()?;
        let rparen = &self.toks[rparen_idx];
        if !matches!(rparen.kind, TokKind::RParen) || rparen_idx <= lparen_idx {
            return None;
        }
        // Collect depth-0 commas strictly inside `(...)`.
        let mut depth = 0i32;
        let mut commas = Vec::new();
        for tok in &self.toks[lparen_idx + 1..rparen_idx] {
            match tok.kind {
                TokKind::LParen | TokKind::LBrace | TokKind::LBracket => depth += 1,
                TokKind::RParen | TokKind::RBrace | TokKind::RBracket => {
                    depth -= 1;
                    if depth < 0 {
                        return None;
                    }
                }
                TokKind::Comma if depth == 0 => commas.push(tok.span),
                _ => {}
            }
        }
        if depth != 0 {
            return None;
        }
        // Drop an optional trailing comma before `)`.
        let content_end = if let Some(&last_comma) = commas.last()
            && last_comma.start >= args.last()?.span.end
        {
            commas.pop();
            last_comma.start
        } else {
            rparen.span.start
        };
        // Pick the unique depth-0 separator comma between each adjacent pair of AST args.
        let mut seps = Vec::with_capacity(args.len() - 1);
        for pair in args.windows(2) {
            let mut matching = commas
                .iter()
                .copied()
                .filter(|c| c.start >= pair[0].span.end && c.end <= pair[1].span.start);
            let sep = matching.next()?;
            if matching.next().is_some() {
                return None;
            }
            seps.push(sep);
        }
        let trim_span = |start: usize, end: usize| -> Option<Span> {
            let first = self.toks.partition_point(|t| t.span.start < start);
            let last_after = self.toks.partition_point(|t| t.span.end <= end);
            if first >= last_after {
                return None;
            }
            Some(Span {
                start: self.toks[first].span.start,
                end: self.toks[last_after - 1].span.end,
            })
        };
        let mut out = Vec::with_capacity(args.len());
        let mut slot_start = lparen.span.end;
        for sep in seps {
            out.push(trim_span(slot_start, sep.start)?);
            slot_start = sep.end;
        }
        out.push(trim_span(slot_start, content_end)?);
        Some(out)
    }

    /// Does `span` hold written all-numeral operator notation (`0 < 1`,
    /// `(1 + 0) < 1`)? A [`Lint::NumeralDefaultCarrier`] raised on a term a
    /// tactic synthesized (`split_all`'s literal comparisons) carries a span
    /// into that tactic's own text, which lands anywhere in the file.
    pub fn holds_numeral_notation(&self, span: Span) -> bool {
        let Some(text) = self.text.get(span.start..span.end) else { return false };
        text.chars().any(|c| c.is_ascii_digit())
            && text.chars().all(|c| {
                c.is_ascii_digit() || c.is_whitespace() || "()_+-*/%<=>≤≥≈".contains(c)
            })
    }

    fn item_tokens(&self, item: &Item) -> impl Iterator<Item = &Tok> {
        let span = item_span(item);
        let first = self.toks.partition_point(|t| t.span.end <= span.start);
        self.toks[first..]
            .iter()
            .take_while(move |t| t.span.end <= span.end)
            .filter(move |t| t.span.start >= span.start)
    }

    pub fn has_written_match_motive(&self, item: &Item, motive_span: Span) -> bool {
        find_expr_in_item_any(item, |e| {
            matches!(&e.kind, ExprKind::Match { generated: false, motive: Some(m), .. } if m.span == motive_span)
        })
        .is_some()
    }

    pub fn has_written_j(&self, item: &Item, span: Span) -> bool {
        find_expr_in_item(item, span, |x| matches!(x.kind, ExprKind::J { .. })).is_some()
    }

    pub fn has_written_cong_fn(&self, item: &Item, span: Span) -> bool {
        find_expr_in_item(item, span, |x| {
            matches!(&x.kind, ExprKind::App { head, args, .. }
                if args.len() == 2
                    && matches!(&args[0].kind, ExprKind::Lam { .. })
                    && matches!(&head.kind, ExprKind::Var(n) if is_explicit_cong_callee(n)))
        })
        .is_some()
    }

    pub fn has_written_cons(&self, item: &Item, span: Span) -> bool {
        find_expr_in_item(item, span, |x| {
            matches!(&x.kind, ExprKind::App { args, named, explicit: false, goal_oriented: false, .. }
                if named.is_empty() && args.len() == 2)
        })
        .is_some()
    }

    pub fn has_written_match_convoy(&self, item: &Item, span: Span) -> bool {
        find_expr_in_item(item, span, |x| build_unconvoyed_match(x).is_some()).is_some()
    }

    pub fn complete_motive_fix(&self, item: &Item, partial: Span, motive_start: usize) -> Option<Span> {
        let item = item_span(item);
        if partial.start < item.start || partial.end > item.end {
            return None;
        }
        // Find the `as` keyword immediately before `motive_start`, and start
        // deleting right after the token preceding `as` so a parenthesized
        // scrutinee `match (e) as λ …` keeps its closing `)`.
        let as_idx = self.toks.iter().rposition(|t| {
            t.span.start >= partial.start
                && t.span.end <= motive_start
                && matches!(&t.kind, TokKind::Ident(s) if s == "as")
        })?;
        let delete_start = self.toks.get(as_idx.checked_sub(1)?)?.span.end;
        let brace = self
            .toks
            .iter()
            .find(|t| t.span.start >= partial.end && matches!(t.kind, TokKind::LBrace))?;
        if delete_start > brace.span.start || self.has_comment(delete_start, brace.span.start) {
            return None;
        }
        Some(Span {
            start: delete_start,
            end: brace.span.start,
        })
    }

    /// Complete a checking-position `Cons(…, …Nil)` → `[…]` edit, withholding
    /// the fix if any comment appears outside element expressions.
    pub fn complete_list_fix(&self, item: &Item, target: Span) -> Option<String> {
        let e = find_expr_in_item(item, target, |x| matches!(x.kind, ExprKind::App { .. }))?;
        let mut elem_spans = Vec::new();
        let mut cur = e;
        loop {
            match &cur.kind {
                ExprKind::Var(_) => break,
                ExprKind::App { head, args, named, explicit: false, goal_oriented: false }
                    if named.is_empty() && args.len() == 2 =>
                {
                    let slots = self.call_arg_spans(cur.span, head.span.end, &[&args[0], &args[1]])?;
                    elem_spans.push(slots[0]);
                    cur = &args[1];
                }
                _ => return None,
            }
        }
        if elem_spans.is_empty() {
            return None;
        }
        let mut prev = target.start;
        let mut rendered = Vec::with_capacity(elem_spans.len());
        for s in elem_spans {
            if s.start < prev || s.end > target.end || self.has_comment(prev, s.start) {
                return None;
            }
            rendered.push(self.slice(s)?);
            prev = s.end;
        }
        if self.has_comment(prev, target.end) {
            return None;
        }
        Some(format!("[{}]", rendered.join(", ")))
    }

    /// Spans of the `depth - 1` inner `j(…)` layers owned by a verified
    /// nested `JRewrite` chain starting at `outer`.
    pub fn j_chain_inner_spans(&self, item: &Item, outer: Span, depth: usize) -> Vec<Span> {
        let mut out = Vec::new();
        if depth <= 1 {
            return out;
        }
        let Some(mut cur) = find_expr_in_item(item, outer, |x| matches!(x.kind, ExprKind::J { .. })) else {
            return out;
        };
        for _ in 1..depth {
            let ExprKind::J { case, .. } = &cur.kind else { break };
            if matches!(case.kind, ExprKind::J { .. }) {
                out.push(case.span);
                cur = case;
            } else {
                break;
            }
        }
        out
    }

    /// Complete a verified `j(proof, λ x _ => P, case)` (or nested chain) →
    /// `rewrite(…, case)` / `rewrite(…, in := case)` edit, withholding the fix
    /// if any comment sits inside a removed motive or gap.
    pub fn complete_j_rewrite_fix(&self, item: &Item, target: Span, plan: JRewritePlan) -> Option<String> {
        if plan.depth == 0 {
            return None;
        }
        let mut cur = find_expr_in_item(item, target, |x| matches!(x.kind, ExprKind::J { .. }))?;
        let mut eq_texts = Vec::with_capacity(plan.depth);
        let mut final_case_slot = None;
        for step in 0..plan.depth {
            let ExprKind::J { proof, motive, case } = &cur.kind else { return None };
            let slots = self.call_arg_spans(cur.span, cur.span.start + 1, &[proof, motive, case])?;
            let (proof_slot, case_slot) = (slots[0], slots[2]);
            if self.has_comment(cur.span.start, proof_slot.start)
                || self.has_comment(proof_slot.end, case_slot.start)
                || self.has_comment(case_slot.end, cur.span.end)
            {
                return None;
            }
            let eq_text = if plan.use_in {
                self.slice(proof_slot)?.to_string()
            } else {
                match &proof.kind {
                    ExprKind::App { head, args, named, explicit: false, .. }
                        if named.is_empty()
                            && args.len() == 1
                            && matches!(&head.kind, ExprKind::Var(n) if n == "sym") =>
                    {
                        let inner_slots = self.call_arg_spans(proof.span, head.span.end, &[&args[0]])?;
                        let inner_slot = inner_slots[0];
                        if self.has_comment(proof.span.start, inner_slot.start)
                            || self.has_comment(inner_slot.end, proof.span.end)
                        {
                            return None;
                        }
                        self.slice(inner_slot)?.to_string()
                    }
                    _ => format!("sym({})", self.slice(proof_slot)?),
                }
            };
            eq_texts.push(eq_text);
            if step + 1 < plan.depth {
                if self.has_comment(case_slot.start, case.span.start)
                    || self.has_comment(case.span.end, case_slot.end)
                {
                    return None;
                }
                cur = case;
            } else {
                final_case_slot = Some(case_slot);
            }
        }
        let case_text = self.slice(final_case_slot?)?;
        if plan.use_in {
            eq_texts.reverse();
            Some(format!("rewrite({}, in := {case_text})", eq_texts.join(", ")))
        } else {
            Some(format!("rewrite({}, {case_text})", eq_texts.join(", ")))
        }
    }

    /// Complete a verified `cong_fn(λ x => C[x], h)` / `T::cong(λ x => C[x], h)` → `cong(h)` edit,
    /// withholding the fix if any comment sits inside the removed lambda or gaps.
    pub fn complete_cong_fn_fix(&self, item: &Item, target: Span) -> Option<String> {
        let e = find_expr_in_item(item, target, |x| {
            matches!(&x.kind, ExprKind::App { head, args, .. }
                if args.len() == 2
                    && matches!(&args[0].kind, ExprKind::Lam { .. })
                    && matches!(&head.kind, ExprKind::Var(n) if is_explicit_cong_callee(n)))
        })?;
        let ExprKind::App { head, args, .. } = &e.kind else { return None };
        let slots = self.call_arg_spans(target, head.span.end, &[&args[0], &args[1]])?;
        let h_slot = slots[1];
        if self.has_comment(target.start, h_slot.start) || self.has_comment(h_slot.end, target.end) {
            return None;
        }
        Some(format!("cong({})", self.slice(h_slot)?))
    }

    /// Complete a verified `(match scrut as λ … { … })(args)` → `match [eq:] scrut { … }`
    /// edit, returning the full span to replace (expanding across any outer parens
    /// around the `match`) and the replacement text. Withholds the fix when comments
    /// sit in removed spans or when an arm renames a variable that is shadowed or
    /// quoted inside its body.
    pub fn complete_convoy_fix(&self, item: &Item, target: Span) -> Option<(Span, String)> {
        let e = find_expr_in_item(item, target, |x| build_unconvoyed_match(x).is_some())?;
        let plan = build_unconvoyed_match(e)?;
        let ExprKind::App { head, args, .. } = &e.kind else { return None };
        let ExprKind::Match { scrut, motive: Some(motive), arms, .. } = &head.kind else {
            return None;
        };

        // Expand `full_start` left across any outer `(` wrapping `head` whose
        // matching `)` sits between `head.span.end` and the `(args)` call.
        let mut full_start = head.span.start;
        let mut wrap_end = head.span.end;
        let call_lparen = self
            .toks
            .iter()
            .find(|t| t.span.start >= wrap_end && matches!(t.kind, TokKind::LParen))?
            .span
            .start;
        loop {
            let prev_idx = self.toks.partition_point(|t| t.span.end <= full_start);
            let next_idx = self.toks.partition_point(|t| t.span.start < wrap_end);
            let Some(prev) = prev_idx.checked_sub(1).and_then(|i| self.toks.get(i)) else {
                break;
            };
            let Some(next) = self.toks.get(next_idx) else {
                break;
            };
            if matches!(prev.kind, TokKind::LParen)
                && matches!(next.kind, TokKind::RParen)
                && next.span.end <= call_lparen
            {
                full_start = prev.span.start;
                wrap_end = next.span.end;
            } else {
                break;
            }
        }
        if self.has_comment(full_start, head.span.start)
            || self.has_comment(head.span.end, target.end)
        {
            return None;
        }

        // Collect disjoint byte-range edits relative to `self.text` within `head.span`.
        let mut edits: Vec<(Span, String)> = Vec::new();

        // 1. Insert `eq: ` right before the scrutinee token when replacing `refl`.
        if plan.uses_refl
            && let Some(eq) = &plan.chosen_eq
        {
            let kw_idx = self.toks.partition_point(|t| t.span.start < head.span.start);
            let scrut_tok = self.toks.get(kw_idx + 1)?;
            if scrut_tok.span.start > scrut.span.start {
                return None;
            }
            edits.push((
                Span { start: scrut_tok.span.start, end: scrut_tok.span.start },
                format!("{eq}: "),
            ));
        }

        // 2. Remove `as <motive>`.
        let motive_span = self.complete_motive_fix(
            item,
            Span { start: scrut.span.end, end: motive.span.end },
            motive.span.start,
        )?;
        edits.push((motive_span, " ".to_string()));

        // 3. For each arm, peel the `args.len()` leading lambda binders and
        //    rename free occurrences of renamed binders inside the arm body.
        let k = args.len();
        for (arm_idx, arm) in arms.iter().enumerate() {
            // Ensure the arm's leading lambda isn't wrapped in extra parens.
            let body_tok_idx = self.toks.partition_point(|t| t.span.start < arm.body.span.start);
            if body_tok_idx == 0 || !matches!(self.toks[body_tok_idx - 1].kind, TokKind::FatArrow) {
                return None;
            }
            let (peeled, kept_binders, rem_body) = peel_arm_lambdas(&arm.body, k)?;
            let renames = &plan.arm_renames[arm_idx];
            if let Some(first_kept) = kept_binders.first() {
                // Leading lambda had extra binders past the peeled ones; only
                // delete the peeled prefix when all involved binders are unannotated
                // (so no shared `(a, b: T)` group is split).
                let first_peeled = peeled.first()?;
                if kept_binders.iter().any(|b| b.ty.is_some())
                    || peeled.iter().any(|b| b.ty.is_some())
                {
                    return None;
                }
                let del_start = first_peeled.span.start;
                let del_end = first_kept.span.start;
                if del_start >= del_end || self.has_comment(del_start, del_end) {
                    return None;
                }
                edits.push((Span { start: del_start, end: del_end }, String::new()));
            } else {
                // Entire leading lambda layer(s) are peeled. Delete from `arm.body.span.start`
                // through the `=>` / `⊢` token right after the last peeled binder.
                let last_peeled = peeled.last()?;
                let sep_idx = self.toks.iter().position(|t| {
                    t.span.start >= last_peeled.span.end
                        && t.span.end <= rem_body.span.start
                        && matches!(t.kind, TokKind::FatArrow | TokKind::Turnstile)
                })?;
                let next_tok = self.toks.get(sep_idx + 1)?;
                let del_start = arm.body.span.start;
                let del_end = next_tok.span.start;
                if del_start >= del_end || self.has_comment(del_start, del_end) {
                    return None;
                }
                edits.push((Span { start: del_start, end: del_end }, String::new()));
            }

            if !renames.is_empty() {
                // Withhold fix if any kept binder or inner binder shadows a
                // renamed/target name, or if `rem_body` contains quotations/splices.
                if kept_binders.iter().any(|b| {
                    renames.iter().any(|(old, new)| b.name == *old || b.name == *new)
                }) || expr_has_quote_or_binder_in(rem_body, renames)
                {
                    return None;
                }
                let start_idx = self.toks.partition_point(|t| t.span.start < rem_body.span.start);
                let mut i = start_idx;
                while let Some(tok) = self.toks.get(i) {
                    if tok.span.start >= rem_body.span.end {
                        break;
                    }
                    if let TokKind::Ident(ident) = &tok.kind
                        && let Some((_, new_name)) = renames.iter().find(|(old, _)| old == ident)
                    {
                        let after_dot = i > 0 && matches!(self.toks[i - 1].kind, TokKind::Dot);
                        let before_assign = self
                            .toks
                            .get(i + 1)
                            .is_some_and(|n| matches!(n.kind, TokKind::ColonEq));
                        if !after_dot && !before_assign {
                            edits.push((tok.span, new_name.clone()));
                        }
                    }
                    i += 1;
                }
            }
        }

        // Apply sub-edits in reverse byte order within `head.span`.
        edits.sort_by_key(|(s, _)| (s.start, s.end));
        for w in edits.windows(2) {
            if w[0].0.end > w[1].0.start {
                return None;
            }
        }
        let mut out = self.slice(head.span)?.to_string();
        for (span, repl) in edits.into_iter().rev() {
            let rel_start = span.start.checked_sub(head.span.start)?;
            let rel_end = span.end.checked_sub(head.span.start)?;
            if rel_end > out.len() {
                return None;
            }
            out.replace_range(rel_start..rel_end, &repl);
        }
        Some((Span { start: full_start, end: target.end }, out))
    }
}

#[derive(Clone, Copy, Default)]
struct ExprContext {
    is_app_head: bool,
    is_rewrite_tail: bool,
    in_type: bool,
}

type ExprLint = fn(&Expr, ExprContext, &Source<'_>, &mut Vec<Finding>);
type SourceLint = fn(&Item, &Source<'_>, &mut Vec<Finding>);

/// The registry. A source-expression lint is one function and one row; the
/// shared total walker supplies nesting, item ownership, and deterministic
/// source order.
const EXPR_LINTS: &[ExprLint] = &[
    match_function_application,
    nested_call,
    unused_pattern_binders,
    redundant_false_elim,
    nested_rewrite,
    redundant_eq_combinator,
];
const SOURCE_LINTS: &[SourceLint] = &[stdlib_unicode_spelling];

pub(crate) fn check_item(item: &Item, source: &Source<'_>) -> Vec<Finding> {
    let mut out = Vec::new();
    for lint in SOURCE_LINTS {
        lint(item, source, &mut out);
    }
    match item {
        Item::Decl(d) => decl(d, source, &mut out),
        Item::Inductive(i) => inductive(i, source, &mut out),
        Item::Class(c) => {
            c.valparams.iter().for_each(|p| param(p, source, &mut out));
            c.extends.iter().for_each(|r| class_ref(r, source, &mut out));
            c.fields.iter().for_each(|f| field(f, source, &mut out));
        }
        Item::Instance(i) => {
            i.valparams.iter().for_each(|p| param(p, source, &mut out));
            class_ref(&i.class, source, &mut out);
            i.requires.iter().for_each(|p| param(p, source, &mut out));
            match &i.body {
                InstanceBody::Block(ds) => ds.iter().for_each(|d| decl(d, source, &mut out)),
                InstanceBody::Literal(fs) => fs.iter().for_each(|f| expr(&f.expr, source, &mut out)),
            }
        }
        Item::Designation(d) => {
            ty(&d.carrier, source, &mut out);
            expr(&d.op, source, &mut out);
        }
        Item::Datarepr(d) => {
            ty(&d.spec, source, &mut out);
            datarepr_body(&d.body, source, &mut out);
        }
        Item::Impl(i) => datarepr_body(&i.body, source, &mut out),
        Item::Generate(g) => expr(&g.generator, source, &mut out),
        Item::Prefixed(p) => {
            expr(&p.generator, source, &mut out);
            decl(&p.decl, source, &mut out);
        }
        Item::PrefixedRecord(p) => {
            expr(&p.generator, source, &mut out);
            inductive(&p.record, source, &mut out);
        }
        Item::Import(_) | Item::UseInstance(_) => {}
    }
    out
}

fn inductive(i: &heather_syntax::InductiveDecl, source: &Source<'_>, out: &mut Vec<Finding>) {
    i.valparams.iter().for_each(|p| param(p, source, out));
    i.extends.iter().for_each(|r| class_ref(r, source, out));
    i.ctors.iter().for_each(|c| {
        c.fields.iter().for_each(|f| field(f, source, out));
        c.result.iter().for_each(|e| expr(e, source, out));
    });
    i.index.iter().for_each(|t| ty(t, source, out));
}

fn decl(d: &Decl, source: &Source<'_>, out: &mut Vec<Finding>) {
    d.params.iter().for_each(|p| param(p, source, out));
    ty(&d.result, source, out);
    if d.kind != DeclKind::Axiom {
        block(&d.body, source, out);
    }
}

fn param(p: &Param, source: &Source<'_>, out: &mut Vec<Finding>) {
    ty(&p.ty, source, out);
}

fn field(f: &FieldDecl, source: &Source<'_>, out: &mut Vec<Finding>) {
    ty(&f.ty, source, out);
}

fn class_ref(r: &ClassRef, source: &Source<'_>, out: &mut Vec<Finding>) {
    r.args.iter().for_each(|t| ty(t, source, out));
    r.index.iter().for_each(|e| expr(e, source, out));
}

fn datarepr_body(body: &DatareprBody, source: &Source<'_>, out: &mut Vec<Finding>) {
    match body {
        DatareprBody::Fields(fs) => fs.iter().for_each(|f| expr(&f.expr, source, out)),
        DatareprBody::Mint(e) => expr(e, source, out),
    }
}

fn block(b: &Block, source: &Source<'_>, out: &mut Vec<Finding>) {
    for s in &b.stmts {
        match s {
            Stmt::Let {
                ty: ann,
                expr: value,
                ..
            } => {
                if let Some(t) = ann {
                    ty(t, source, out);
                }
                let value = heather_syntax::unwrap_let_instance(value).unwrap_or(value);
                expr(value, source, out);
            }
            Stmt::LetRecord { expr: value, .. } | Stmt::LetCode { expr: value, .. } => {
                expr(value, source, out)
            }
        }
    }
    expr(&b.result, source, out);
    for on in &b.ons {
        if let heather_syntax::OnTarget::Stmt(t) = &on.target {
            ty(t, source, out);
        }
        expr(&on.expr, source, out);
    }
}

fn ty(t: &Ty, source: &Source<'_>, out: &mut Vec<Finding>) {
    match &t.kind {
        TyKind::Nat
        | TyKind::Univ { .. }
        | TyKind::Ctx
        | TyKind::TyCode { .. }
        | TyKind::Splice { .. } => {}
        TyKind::Eq(a, b) => {
            expr_in_type(a, source, out);
            expr_in_type(b, source, out);
        }
        TyKind::OfExpr(e) | TyKind::Fin(e) => expr_in_type(e, source, out),
        // A `def`'s inferred type is its value, linted as its body.
        TyKind::TypeOf(_) => {}
        TyKind::Named { args, .. } => args.iter().for_each(|a| ty(a, source, out)),
        TyKind::Squash(inner) => ty(inner, source, out),
        TyKind::Tuple { fields, .. } => for f in fields { ty(&f.ty, source, out) },
        TyKind::Vec { elem, len } => {
            ty(elem, source, out);
            expr_in_type(len, source, out);
        }
        TyKind::Fn { dom, cod, .. } => {
            ty(dom, source, out);
            ty(cod, source, out);
        }
        TyKind::Code { ty: body, .. } => ty(body, source, out),
    }
}

fn expr(e: &Expr, source: &Source<'_>, out: &mut Vec<Finding>) {
    expr_with_context(e, ExprContext::default(), source, out);
}

fn expr_in_type(e: &Expr, source: &Source<'_>, out: &mut Vec<Finding>) {
    expr_with_context(e, ExprContext { in_type: true, ..ExprContext::default() }, source, out);
}

fn expr_with_context(e: &Expr, context: ExprContext, source: &Source<'_>, out: &mut Vec<Finding>) {
    for lint in EXPR_LINTS {
        lint(e, context, source, out);
    }
    let child_ctx = ExprContext { in_type: context.in_type, ..ExprContext::default() };
    match &e.kind {
        ExprKind::Var(_)
        | ExprKind::OpSymbol { .. }
        | ExprKind::Univ { .. }
        | ExprKind::Num(_)
        | ExprKind::SuffixedNum { .. }
        | ExprKind::Scaled(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::ByteStr(_)
        | ExprKind::ByteChar(_)
        | ExprKind::ArgSlot(_)
        | ExprKind::Refl
        | ExprKind::AutoRefl
        | ExprKind::Hole(_) => {}
        ExprKind::TyLit(t) => ty(t, source, out),
        ExprKind::Ascribe { expr: e, ty: t } => {
            ty(t, source, out);
            expr_with_context(e, child_ctx, source, out);
        }
        ExprKind::App {
            head, args, named, ..
        } => {
            expr_with_context(
                head,
                ExprContext { is_app_head: true, is_rewrite_tail: false, in_type: context.in_type },
                source,
                out,
            );
            let is_rw = is_call_form_rewrite(e, source).is_some();
            let last = args.len().saturating_sub(1);
            for (i, a) in args.iter().enumerate() {
                let ctx = ExprContext {
                    is_app_head: false,
                    is_rewrite_tail: is_rw && i == last,
                    in_type: context.in_type,
                };
                expr_with_context(a, ctx, source, out);
            }
            named.iter().for_each(|a| expr_with_context(&a.expr, child_ctx, source, out));
        }
        ExprKind::TyApp { head, args } => {
            expr_with_context(head, child_ctx, source, out);
            args.iter().for_each(|a| ty(a, source, out));
        }
        ExprKind::Lam { binders, body } => {
            binders
                .iter()
                .filter_map(|b| b.ty.as_ref())
                .for_each(|t| ty(t, source, out));
            expr_with_context(body, child_ctx, source, out);
        }
        ExprKind::CollectionLit(xs) => xs.iter().for_each(|x| expr_with_context(x, child_ctx, source, out)),
        ExprKind::Eq(a, b) => {
            expr_in_type(a, source, out);
            expr_in_type(b, source, out);
        }
        ExprKind::Index { recv: a, idx: b } => {
            expr_with_context(a, child_ctx, source, out);
            expr_with_context(b, child_ctx, source, out);
        }
        ExprKind::Slice { recv, lo, hi } => {
            expr_with_context(recv, child_ctx, source, out);
            if let Some(a) = lo { expr_with_context(a, child_ctx, source, out); }
            if let Some(b) = hi { expr_with_context(b, child_ctx, source, out); }
        }
        ExprKind::RecordUpdate { base, fields } => {
            expr_with_context(base, child_ctx, source, out);
            for f in fields {
                expr_with_context(&f.expr, child_ctx, source, out);
            }
        }
        ExprKind::Match {
            scrut,
            motive,
            arms,
            ..
        } => {
            expr_with_context(scrut, child_ctx, source, out);
            motive.iter().for_each(|m| expr_in_type(m, source, out));
            arms.iter().for_each(|a| expr_with_context(&a.body, child_ctx, source, out));
        }
        ExprKind::MatchCode {
            scrut,
            motive,
            arms,
        } => {
            expr_with_context(scrut, child_ctx, source, out);
            ty(motive, source, out);
            arms.iter().for_each(|a| expr_with_context(&a.body, child_ctx, source, out));
        }
        ExprKind::Dot {
            recv, tyargs, args, named, ..
        } => {
            expr_with_context(recv, child_ctx, source, out);
            tyargs.iter().for_each(|t| ty(t, source, out));
            args.iter().flatten().for_each(|a| expr_with_context(a, child_ctx, source, out));
            named.iter().for_each(|a| expr_with_context(&a.expr, child_ctx, source, out));
        }
        ExprKind::RecordLit { tyargs, fields, .. } => {
            tyargs.iter().for_each(|t| ty(t, source, out));
            fields.iter().for_each(|f| expr_with_context(&f.expr, child_ctx, source, out));
        }
        ExprKind::Block(b) => block(b, source, out),
        ExprKind::Quote(x) | ExprKind::Splice(x) => expr_with_context(x, child_ctx, source, out),
        ExprKind::J {
            proof,
            motive,
            case,
        } => {
            expr_with_context(proof, child_ctx, source, out);
            expr_in_type(motive, source, out);
            expr_with_context(case, child_ctx, source, out);
        }
    }
}

fn match_function_application(e: &Expr, _context: ExprContext, source: &Source<'_>, out: &mut Vec<Finding>) {
    let ExprKind::Lam { binders, body } = &e.kind else {
        return;
    };
    let ExprKind::App {
        head,
        args,
        named,
        explicit,
        ..
    } = &body.kind
    else {
        return;
    };
    if *explicit || !named.is_empty() || args.is_empty() || args.len() > binders.len() {
        return;
    }
    let ExprKind::Match {
        motive: Some(motive),
        generated: false,
        ..
    } = &head.kind
    else {
        return;
    };
    let ExprKind::Lam {
        body: motive_body, ..
    } = &motive.kind
    else {
        return;
    };
    if !matches!(&motive_body.kind, ExprKind::TyLit(t) if matches!(t.kind, TyKind::Fn { .. })) {
        return;
    }
    let tail = &binders[binders.len() - args.len()..];
    if !tail
        .iter()
        .zip(args)
        .all(|(binder, arg)| matches!(&arg.kind, ExprKind::Var(name) if name == &binder.name))
    {
        return;
    }
    // Safe beta-eta fix when none of the dropped trailing binders occur free in
    // the `match` itself (and no comments live in the dropped prefix/suffix).
    let fix = (|| {
        if tail.iter().any(|b| mentions_binder(head, &b.name)) {
            return None;
        }
        let match_text = source.slice(head.span)?;
        if source.has_comment(head.span.end, e.span.end) {
            return None;
        }
        if tail.len() == binders.len() {
            if source.has_comment(e.span.start, head.span.start) {
                return None;
            }
            Some(crate::LintFix { span: e.span, replacement: match_text.to_string() })
        } else {
            // Only rewrite a partial binder prefix when all binders are unannotated,
            // so we never split a grouped `(a, b: T)` annotation.
            if binders.iter().any(|b| b.ty.is_some()) {
                return None;
            }
            let keep_end = binders[binders.len() - tail.len() - 1].span.end;
            if source.has_comment(keep_end, head.span.start) {
                return None;
            }
            let prefix = source.slice(Span { start: e.span.start, end: keep_end })?;
            Some(crate::LintFix {
                span: e.span,
                replacement: format!("{prefix} => {match_text}"),
            })
        }
    })();
    let names = tail
        .iter()
        .map(|b| format!("`{}`", b.name))
        .collect::<Vec<_>>()
        .join(", ");
    out.push(Finding {
        lint: Lint::MatchFunctionApplication,
        msg: format!(
            "this `match` returns a function only to be immediately applied to {names}; \
             move the trailing lambda binder{} into the match result so the match is in \
             checking position, where its motive may be inferable",
            if tail.len() == 1 { "" } else { "s" },
        ),
        span: head.span,
        fix,
    });
}

fn nested_call(e: &Expr, context: ExprContext, source: &Source<'_>, out: &mut Vec<Finding>) {
    if context.is_app_head {
        return;
    }
    let ExprKind::App {
        head,
        args,
        named,
        explicit,
        ..
    } = &e.kind
    else {
        return;
    };
    if *explicit || args.is_empty() || !named.is_empty() {
        return;
    }
    let mut inner_calls = Vec::new();
    let mut cur = head.as_ref();
    while let ExprKind::App {
        head: inner_head,
        args: inner_args,
        named: inner_named,
        explicit: inner_explicit,
        ..
    } = &cur.kind
    {
        if *inner_explicit || inner_args.is_empty() || !inner_named.is_empty() {
            return;
        }
        inner_calls.push(cur);
        cur = inner_head.as_ref();
    }
    if inner_calls.is_empty() {
        return;
    }
    // Keep this a surface-equivalent rewrite, not advice to inline a computed
    // function value. Type applications still have a directly named callee.
    let mut callee = cur;
    while let ExprKind::TyApp { head, .. } = &callee.kind {
        callee = head;
    }
    if !matches!(callee.kind, ExprKind::Var(_)) {
        return;
    }
    // Template emission takes a name; the outer call applies its emitted
    // payload. Flattening crosses that boundary and is not a valid rewrite.
    // This syntax-only lint conservatively also skips user namesakes.
    if matches!(&callee.kind, ExprKind::Var(name) if name == "emit_code") {
        return;
    }
    // Build a minimal fix spanning only the `)(` boundaries (and middle args
    // for 3+ chained calls), withholding it if a comment sits between `)` and `(`.
    inner_calls.reverse();
    let fix = nested_call_fix(source, &inner_calls);
    out.push(Finding {
        lint: Lint::NestedCall,
        msg: "consecutive calls to the same function can use one argument list; write `f(a, b)` instead of `f(a)(b)`".into(),
        span: e.span,
        fix,
    });
}

fn nested_call_fix(source: &Source<'_>, inner_calls: &[&Expr]) -> Option<crate::LintFix> {
    let mut cuts: Vec<(usize, usize)> = Vec::with_capacity(inner_calls.len());
    for call in inner_calls {
        let rparen_idx = source
            .toks
            .binary_search_by_key(&call.span.end, |t| t.span.end)
            .ok()?;
        let rparen = &source.toks[rparen_idx];
        if !matches!(rparen.kind, TokKind::RParen) {
            return None;
        }
        let lparen = source.toks.get(rparen_idx + 1)?;
        if !matches!(lparen.kind, TokKind::LParen) {
            return None;
        }
        let cut_start = if rparen_idx > 0 && matches!(source.toks[rparen_idx - 1].kind, TokKind::Comma) {
            source.toks[rparen_idx - 1].span.start
        } else {
            rparen.span.start
        };
        if source.has_comment(cut_start, lparen.span.end) {
            return None;
        }
        cuts.push((cut_start, lparen.span.end));
    }
    let first_start = cuts.first()?.0;
    let last_end = cuts.last()?.1;
    let mut replacement = String::new();
    for (i, &(_, lparen_end)) in cuts.iter().enumerate() {
        replacement.push_str(", ");
        if let Some(&(next_start, _)) = cuts.get(i + 1) {
            replacement.push_str(source.slice(Span { start: lparen_end, end: next_start })?);
        }
    }
    Some(crate::LintFix {
        span: Span { start: first_start, end: last_end },
        replacement,
    })
}

fn redundant_false_elim(e: &Expr, _context: ExprContext, source: &Source<'_>, out: &mut Vec<Finding>) {
    let ExprKind::App { head, args, named, explicit: false, .. } = &e.kind else {
        return;
    };
    if !named.is_empty() || args.len() != 1 || !matches!(&head.kind, ExprKind::Var(n) if n == "false_elim") {
        return;
    }
    let inner = &args[0];
    let ExprKind::App {
        head: inner_head,
        args: inner_args,
        named: inner_named,
        explicit: false,
        ..
    } = &inner.kind
    else {
        return;
    };
    if !inner_named.is_empty()
        || inner_args.len() != 1
        || !matches!(&inner_head.kind, ExprKind::Var(n) if n == "absurd")
    {
        return;
    }
    let fix = (|| {
        let slots = source.call_arg_spans(e.span, head.span.end, &[inner])?;
        let inner_slot = slots[0];
        if source.has_comment(e.span.start, inner_slot.start)
            || source.has_comment(inner_slot.end, e.span.end)
        {
            return None;
        }
        Some(crate::LintFix {
            span: e.span,
            replacement: source.slice(inner_slot)?.to_string(),
        })
    })();
    out.push(Finding {
        lint: Lint::RedundantFalseElim,
        msg: "`false_elim(absurd(…))` is redundant: `absurd(…)` checks at any expected type directly".into(),
        span: e.span,
        fix,
    });
}

fn is_call_form_rewrite<'a>(e: &'a Expr, source: &Source<'_>) -> Option<(&'a Expr, &'a [Expr])> {
    let ExprKind::App { head, args, named, explicit: false, .. } = &e.kind else {
        return None;
    };
    if !named.is_empty() || args.len() < 2 || !matches!(&head.kind, ExprKind::Var(n) if n == "rewrite") {
        return None;
    }
    // Block-statement `rewrite h;` desugars to the same AST shape, but its
    // source starts with `rewrite` followed by a non-`(` token (and ends at `}`).
    let text = source.slice(e.span)?;
    if !text.ends_with(')') {
        return None;
    }
    let after_head = source.toks.partition_point(|t| t.span.start < head.span.end);
    if !matches!(source.toks.get(after_head), Some(t) if matches!(t.kind, TokKind::LParen)) {
        return None;
    }
    Some((head, args))
}

fn nested_rewrite(e: &Expr, context: ExprContext, source: &Source<'_>, out: &mut Vec<Finding>) {
    if context.is_rewrite_tail {
        return;
    }
    let Some((outer_head, outer_args)) = is_call_form_rewrite(e, source) else {
        return;
    };
    let tail0 = outer_args.last().expect("len >= 2");
    let Some((mut cur_head, mut cur_args)) = is_call_form_rewrite(tail0, source) else {
        return;
    };
    let mut cur_span = tail0.span;
    let fix = (|| {
        let outer_refs: Vec<&Expr> = outer_args.iter().collect();
        let outer_slots = source.call_arg_spans(e.span, outer_head.span.end, &outer_refs)?;
        let mut all_args: Vec<Span> = outer_slots[..outer_slots.len() - 1].to_vec();
        loop {
            let cur_refs: Vec<&Expr> = cur_args.iter().collect();
            let cur_slots = source.call_arg_spans(cur_span, cur_head.span.end, &cur_refs)?;
            all_args.extend_from_slice(&cur_slots[..cur_slots.len() - 1]);
            let tail = cur_args.last().expect("len >= 2");
            if let Some((next_head, next_args)) = is_call_form_rewrite(tail, source) {
                cur_head = next_head;
                cur_args = next_args;
                cur_span = tail.span;
            } else {
                all_args.push(*cur_slots.last()?);
                break;
            }
        }
        let mut prev = e.span.start;
        let mut rendered = Vec::with_capacity(all_args.len());
        for s in all_args {
            if s.start < prev || s.end > e.span.end || source.has_comment(prev, s.start) {
                return None;
            }
            rendered.push(source.slice(s)?);
            prev = s.end;
        }
        if source.has_comment(prev, e.span.end) {
            return None;
        }
        Some(crate::LintFix {
            span: e.span,
            replacement: format!("rewrite({})", rendered.join(", ")),
        })
    })();
    out.push(Finding {
        lint: Lint::NestedRewrite,
        msg: "nested `rewrite` calls can be combined into one; write `rewrite(h₁, h₂, e)` instead of `rewrite(h₁, rewrite(h₂, e))`".into(),
        span: e.span,
        fix,
    });
}

/// Callees that take an explicit congruence context lambda `(λ x => C[x], h)`
/// replaceable by `cong(h)` when anti-unification succeeds.
pub(crate) fn is_explicit_cong_callee(name: &str) -> bool {
    name == "cong_fn" || name.ends_with("::cong")
}

fn redundant_eq_combinator(e: &Expr, context: ExprContext, source: &Source<'_>, out: &mut Vec<Finding>) {
    if context.in_type {
        return;
    }
    let ExprKind::App { head, args, named, explicit: false, goal_oriented: false } = &e.kind else {
        return;
    };
    if !named.is_empty() {
        return;
    }
    let ExprKind::Var(callee) = &head.kind else {
        return;
    };

    let (msg, kept_slot): (&'static str, Option<Span>) = match (callee.as_str(), args.as_slice()) {
        ("trans", [a, b]) if matches!(a.kind, ExprKind::Refl) => (
            "`trans(refl, …)` is redundant; write the second proof directly",
            source.call_arg_spans(e.span, head.span.end, &[a, b]).map(|s| s[1]),
        ),
        ("trans", [a, b]) if matches!(b.kind, ExprKind::Refl) => (
            "`trans(…, refl)` is redundant; write the first proof directly",
            source.call_arg_spans(e.span, head.span.end, &[a, b]).map(|s| s[0]),
        ),
        ("sym", [a]) if matches!(a.kind, ExprKind::Refl) => {
            let fix = (!source.has_comment(e.span.start, e.span.end)).then(|| crate::LintFix {
                span: e.span,
                replacement: "refl".into(),
            });
            out.push(Finding {
                lint: Lint::RedundantEqCombinator,
                msg: "`sym(refl)` is redundant; write `refl`".into(),
                span: e.span,
                fix,
            });
            return;
        }
        ("sym", [a]) => {
            let ExprKind::App {
                head: inner_head,
                args: inner_args,
                named: inner_named,
                explicit: false,
                goal_oriented: false,
            } = &a.kind
            else {
                return;
            };
            if !inner_named.is_empty()
                || inner_args.len() != 1
                || !matches!(&inner_head.kind, ExprKind::Var(n) if n == "sym")
            {
                return;
            }
            (
                "`sym(sym(…))` is redundant; write the inner proof directly",
                source.call_arg_spans(a.span, inner_head.span.end, &[&inner_args[0]]).map(|s| s[0]),
            )
        }
        ("rewrite", [a, b])
            if matches!(a.kind, ExprKind::Refl) && is_call_form_rewrite(e, source).is_some() =>
        {
            (
                "`rewrite(refl, …)` is redundant; write the proof directly",
                source.call_arg_spans(e.span, head.span.end, &[a, b]).map(|s| s[1]),
            )
        }
        _ => return,
    };

    let fix = kept_slot.and_then(|slot| {
        if source.has_comment(e.span.start, slot.start)
            || source.has_comment(slot.end, e.span.end)
        {
            return None;
        }
        Some(crate::LintFix {
            span: e.span,
            replacement: source.slice(slot)?.to_string(),
        })
    });
    out.push(Finding {
        lint: Lint::RedundantEqCombinator,
        msg: msg.into(),
        span: e.span,
        fix,
    });
}

/// Candidate un-convoyed `match` built for a checking-position review probe.
pub(crate) struct ConvoyPlan {
    pub candidate: Expr,
    pub uses_refl: bool,
    pub chosen_eq: Option<String>,
    pub arm_renames: Vec<Vec<(String, String)>>,
}

/// Peel `k` leading lambda binders from an arm body, crossing nested lambdas
/// (`λ a => λ b => …`). Returns `(peeled_binders, remaining_binders_in_last_lam, inner_body)`.
fn peel_arm_lambdas<'a>(
    mut e: &'a Expr,
    k: usize,
) -> Option<(Vec<&'a heather_syntax::LamBinder>, &'a [heather_syntax::LamBinder], &'a Expr)> {
    let mut peeled = Vec::with_capacity(k);
    while peeled.len() < k {
        let ExprKind::Lam { binders, body } = &e.kind else {
            return None;
        };
        let need = k - peeled.len();
        if binders.len() > need {
            peeled.extend(binders[..need].iter());
            return Some((peeled, &binders[need..], body));
        }
        peeled.extend(binders.iter());
        e = body;
    }
    Some((peeled, &[], e))
}

/// Build an un-convoyed candidate `match` for `(match scrut as λ y => P(y) → … { arms })(args)`
/// where `args` are either all bare local variables, or `refl` followed by bare local variables.
pub(crate) fn build_unconvoyed_match(e: &Expr) -> Option<ConvoyPlan> {
    let ExprKind::App { head, args, named, explicit: false, goal_oriented: false } = &e.kind else {
        return None;
    };
    if !named.is_empty() || args.is_empty() {
        return None;
    }
    let ExprKind::Match { form, eqbind, scrut, motive: Some(motive), arms, generated: false, test: None } = &head.kind else {
        return None;
    };
    if !matches!(form, MatchForm::Match | MatchForm::Split) || arms.is_empty() {
        return None;
    }
    let ExprKind::Lam { body: motive_body, .. } = &motive.kind else {
        return None;
    };
    if !matches!(&motive_body.kind, ExprKind::TyLit(t) if matches!(t.kind, TyKind::Fn { .. })) {
        return None;
    }

    let uses_refl = matches!(args[0].kind, ExprKind::Refl);
    if uses_refl && eqbind.is_some() {
        return None;
    }
    let mut arg_names: Vec<Option<String>> = Vec::with_capacity(args.len());
    for (idx, a) in args.iter().enumerate() {
        if idx == 0 && uses_refl {
            arg_names.push(None);
        } else if let ExprKind::Var(name) = &a.kind {
            arg_names.push(Some(name.clone()));
        } else {
            return None;
        }
    }

    // Peel `args.len()` leading lambda binders from every arm first.
    let k = args.len();
    let mut peeled_arms = Vec::with_capacity(arms.len());
    for arm in arms {
        peeled_arms.push(peel_arm_lambdas(&arm.body, k)?);
    }

    // Choose the `match h:` equality binder name when `args[0]` is `refl`.
    let chosen_eq = if uses_refl {
        let mut chosen: Option<String> = None;
        for (peeled, _, _) in &peeled_arms {
            let name = &peeled[0].name;
            if name != "_" && chosen.is_none() {
                chosen = Some(name.clone());
            }
        }
        chosen
    } else {
        eqbind.clone()
    };

    // Build rewritten arms with capture-avoiding variable renaming.
    let mut new_arms = Vec::with_capacity(arms.len());
    let mut arm_renames = Vec::with_capacity(arms.len());
    for (arm, (peeled, kept_binders, inner_body)) in arms.iter().zip(peeled_arms) {
        let mut pat_names: Vec<&str> = Vec::new();
        for p in &arm.binders {
            pat_names.extend(pattern_names(p));
        }
        if let Some(eq) = &chosen_eq
            && pat_names.contains(&eq.as_str())
        {
            return None;
        }
        let mut renames: Vec<(String, String)> = Vec::new();
        for (i, binder) in peeled.iter().enumerate() {
            let target = if uses_refl && i == 0 {
                chosen_eq.as_deref()
            } else {
                arg_names[i].as_deref()
            };
            let Some(target) = target else { continue };
            // Applied variable cannot be shadowed by pattern binders or `chosen_eq`.
            if pat_names.contains(&target)
                || (!(uses_refl && i == 0) && chosen_eq.as_deref() == Some(target))
            {
                return None;
            }
            if binder.name == "_" {
                continue;
            }
            // If an earlier binder in this same arm was shadowed by a later
            // peeled binder of the same name, skip conservatively.
            if peeled[i + 1..].iter().any(|later| later.name == binder.name) {
                return None;
            }
            if binder.name != target {
                if kept_binders.iter().any(|kb| kb.name == binder.name || kb.name == target) {
                    return None;
                }
                renames.push((binder.name.clone(), target.to_string()));
            }
        }
        let mut new_inner = inner_body.clone();
        if !renames.is_empty() && !subst_vars_expr(&mut new_inner, &renames) {
            return None;
        }
        let new_body = if kept_binders.is_empty() {
            new_inner
        } else {
            Expr {
                kind: ExprKind::Lam {
                    binders: kept_binders.to_vec(),
                    body: Box::new(new_inner),
                },
                span: arm.body.span,
            }
        };
        new_arms.push(heather_syntax::Arm {
            ctor: arm.ctor.clone(),
            default: arm.default,
            binders: arm.binders.clone(),
            body: new_body,
            span: arm.span,
        });
        arm_renames.push(renames);
    }

    let candidate = Expr {
        kind: ExprKind::Match {
            form: *form,
            generated: false,
            scrut: scrut.clone(),
            eqbind: chosen_eq.clone(),
            motive: None,
            arms: new_arms,
            test: None,
        },
        span: e.span,
    };
    Some(ConvoyPlan { candidate, uses_refl, chosen_eq, arm_renames })
}

/// Capture-avoiding variable renaming in an AST expression. Returns `false` if
/// any target variable would be captured by an inner binder (or if a quotation/splice
/// is encountered while active renames exist).
fn subst_vars_expr(e: &mut Expr, renames: &[(String, String)]) -> bool {
    if renames.is_empty() {
        return true;
    }
    match &mut e.kind {
        ExprKind::Var(name) => {
            if let Some((_, new)) = renames.iter().find(|(old, _)| old == name) {
                *name = new.clone();
            }
            true
        }
        ExprKind::OpSymbol { .. }
        | ExprKind::Univ { .. }
        | ExprKind::Num(_)
        | ExprKind::SuffixedNum { .. }
        | ExprKind::Scaled(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::ByteStr(_)
        | ExprKind::ByteChar(_)
        | ExprKind::ArgSlot(_)
        | ExprKind::Refl
        | ExprKind::AutoRefl
        | ExprKind::Hole(_) => true,
        ExprKind::TyLit(t) => subst_vars_ty(t, renames),
        ExprKind::Ascribe { expr, ty } => subst_vars_ty(ty, renames) && subst_vars_expr(expr, renames),
        ExprKind::App { head, args, named, .. } => {
            subst_vars_expr(head, renames)
                && args.iter_mut().all(|a| subst_vars_expr(a, renames))
                && named.iter_mut().all(|a| subst_vars_expr(&mut a.expr, renames))
        }
        ExprKind::TyApp { head, args } => {
            subst_vars_expr(head, renames) && args.iter_mut().all(|t| subst_vars_ty(t, renames))
        }
        ExprKind::Lam { binders, body } => {
            let mut active = renames.to_vec();
            for b in binders {
                if let Some(t) = &mut b.ty && !subst_vars_ty(t, &active) {
                    return false;
                }
                if active.iter().any(|(_, new)| new == &b.name) {
                    return false;
                }
                active.retain(|(old, _)| old != &b.name);
            }
            subst_vars_expr(body, &active)
        }
        ExprKind::CollectionLit(xs) => xs.iter_mut().all(|x| subst_vars_expr(x, renames)),
        ExprKind::Eq(a, b) | ExprKind::Index { recv: a, idx: b } => {
            subst_vars_expr(a, renames) && subst_vars_expr(b, renames)
        }
        ExprKind::Slice { recv, lo, hi } => {
            subst_vars_expr(recv, renames)
                && lo.as_mut().is_none_or(|a| subst_vars_expr(a, renames))
                && hi.as_mut().is_none_or(|b| subst_vars_expr(b, renames))
        }
        ExprKind::RecordUpdate { base, fields } => {
            subst_vars_expr(base, renames)
                && fields.iter_mut().all(|f| subst_vars_expr(&mut f.expr, renames))
        }
        ExprKind::Match { scrut, motive, arms, eqbind, .. } => {
            if !subst_vars_expr(scrut, renames) {
                return false;
            }
            if let Some(m) = motive && !subst_vars_expr(m, renames) {
                return false;
            }
            for arm in arms {
                let mut active = renames.to_vec();
                for p in &arm.binders {
                    for name in pattern_names(p) {
                        if active.iter().any(|(_, new)| new == name) {
                            return false;
                        }
                        active.retain(|(old, _)| old != name);
                    }
                }
                if let Some(eq) = eqbind {
                    if active.iter().any(|(_, new)| new == eq) {
                        return false;
                    }
                    active.retain(|(old, _)| old != eq);
                }
                if !subst_vars_expr(&mut arm.body, &active) {
                    return false;
                }
            }
            true
        }
        ExprKind::MatchCode { scrut, motive, arms } => {
            if !subst_vars_expr(scrut, renames) || !subst_vars_ty(motive, renames) {
                return false;
            }
            for arm in arms {
                let mut active = renames.to_vec();
                for p in &arm.binders {
                    for name in pattern_names(p) {
                        if active.iter().any(|(_, new)| new == name) {
                            return false;
                        }
                        active.retain(|(old, _)| old != name);
                    }
                }
                if !subst_vars_expr(&mut arm.body, &active) {
                    return false;
                }
            }
            true
        }
        ExprKind::Dot { recv, tyargs, args, named, .. } => {
            subst_vars_expr(recv, renames)
                && tyargs.iter_mut().all(|t| subst_vars_ty(t, renames))
                && args.iter_mut().flatten().all(|a| subst_vars_expr(a, renames))
                && named.iter_mut().all(|a| subst_vars_expr(&mut a.expr, renames))
        }
        ExprKind::RecordLit { tyargs, fields, .. } => {
            tyargs.iter_mut().all(|t| subst_vars_ty(t, renames))
                && fields.iter_mut().all(|f| subst_vars_expr(&mut f.expr, renames))
        }
        ExprKind::Block(b) => {
            let mut active = renames.to_vec();
            for s in &mut b.stmts {
                match s {
                    Stmt::Let { name, ty, expr, .. } => {
                        if let Some(t) = ty && !subst_vars_ty(t, &active) {
                            return false;
                        }
                        if !subst_vars_expr(expr, &active) {
                            return false;
                        }
                        if active.iter().any(|(_, new)| new == name) {
                            return false;
                        }
                        active.retain(|(old, _)| old != name);
                    }
                    Stmt::LetRecord { fields, expr, .. } => {
                        if !subst_vars_expr(expr, &active) {
                            return false;
                        }
                        for f in fields {
                            for name in pattern_names(&f.pat) {
                                if active.iter().any(|(_, new)| new == name) {
                                    return false;
                                }
                                active.retain(|(old, _)| old != name);
                            }
                        }
                    }
                    Stmt::LetCode { name, expr, .. } => {
                        if !subst_vars_expr(expr, &active) {
                            return false;
                        }
                        if active.iter().any(|(_, new)| new == name) {
                            return false;
                        }
                        active.retain(|(old, _)| old != name);
                    }
                }
            }
            if !subst_vars_expr(&mut b.result, &active) {
                return false;
            }
            for on in &mut b.ons {
                if let heather_syntax::OnTarget::Stmt(t) = &mut on.target
                    && !subst_vars_ty(t, &active)
                {
                    return false;
                }
                if !subst_vars_expr(&mut on.expr, &active) {
                    return false;
                }
            }
            true
        }
        ExprKind::Quote(_) | ExprKind::Splice(_) => false,
        ExprKind::J { proof, motive, case } => {
            subst_vars_expr(proof, renames)
                && subst_vars_expr(motive, renames)
                && subst_vars_expr(case, renames)
        }
    }
}

fn subst_vars_ty(t: &mut Ty, renames: &[(String, String)]) -> bool {
    if renames.is_empty() {
        return true;
    }
    match &mut t.kind {
        TyKind::Nat | TyKind::Univ { .. } | TyKind::Ctx | TyKind::TyCode { .. } => true,
        TyKind::Splice { .. } => false,
        TyKind::Eq(a, b) => subst_vars_expr(a, renames) && subst_vars_expr(b, renames),
        TyKind::OfExpr(e) | TyKind::Fin(e) | TyKind::TypeOf(e) => subst_vars_expr(e, renames),
        TyKind::Named { name, args } => {
            if let Some((_, new)) = renames.iter().find(|(old, _)| old == name) {
                *name = new.clone();
            }
            args.iter_mut().all(|a| subst_vars_ty(a, renames))
        }
        TyKind::Squash(inner) | TyKind::Code { ty: inner, .. } => subst_vars_ty(inner, renames),
        TyKind::Tuple { fields, .. } => fields.iter_mut().all(|f| subst_vars_ty(&mut f.ty, renames)),
        TyKind::Vec { elem, len } => subst_vars_ty(elem, renames) && subst_vars_expr(len, renames),
        TyKind::Fn { binder, dom, cod, .. } => {
            if !subst_vars_ty(dom, renames) {
                return false;
            }
            let mut active = renames.to_vec();
            if let Some(name) = binder {
                if active.iter().any(|(_, new)| new == name) {
                    return false;
                }
                active.retain(|(old, _)| old != name);
            }
            subst_vars_ty(cod, &active)
        }
    }
}

/// Conservative check for token-level identifier renaming: returns `true` if `e`
/// contains a quotation/splice or binds any name participating in `renames`.
fn expr_has_quote_or_binder_in(e: &Expr, renames: &[(String, String)]) -> bool {
    let conflicts = |name: &str| renames.iter().any(|(old, new)| old == name || new == name);
    match &e.kind {
        ExprKind::Quote(_) | ExprKind::Splice(_) => true,
        ExprKind::Var(_)
        | ExprKind::OpSymbol { .. }
        | ExprKind::Univ { .. }
        | ExprKind::Num(_)
        | ExprKind::SuffixedNum { .. }
        | ExprKind::Scaled(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::ByteStr(_)
        | ExprKind::ByteChar(_)
        | ExprKind::ArgSlot(_)
        | ExprKind::Refl
        | ExprKind::AutoRefl
        | ExprKind::Hole(_) => false,
        ExprKind::TyLit(t) => ty_has_quote_or_binder_in(t, renames),
        ExprKind::Ascribe { expr, ty } => {
            ty_has_quote_or_binder_in(ty, renames) || expr_has_quote_or_binder_in(expr, renames)
        }
        ExprKind::App { head, args, named, .. } => {
            expr_has_quote_or_binder_in(head, renames)
                || args.iter().any(|a| expr_has_quote_or_binder_in(a, renames))
                || named.iter().any(|a| expr_has_quote_or_binder_in(&a.expr, renames))
        }
        ExprKind::TyApp { head, args } => {
            expr_has_quote_or_binder_in(head, renames)
                || args.iter().any(|t| ty_has_quote_or_binder_in(t, renames))
        }
        ExprKind::Lam { binders, body } => {
            binders.iter().any(|b| {
                conflicts(&b.name) || b.ty.as_ref().is_some_and(|t| ty_has_quote_or_binder_in(t, renames))
            }) || expr_has_quote_or_binder_in(body, renames)
        }
        ExprKind::CollectionLit(xs) => xs.iter().any(|x| expr_has_quote_or_binder_in(x, renames)),
        ExprKind::Eq(a, b) | ExprKind::Index { recv: a, idx: b } => {
            expr_has_quote_or_binder_in(a, renames) || expr_has_quote_or_binder_in(b, renames)
        }
        ExprKind::Slice { recv, lo, hi } => {
            expr_has_quote_or_binder_in(recv, renames)
                || lo.as_ref().is_some_and(|a| expr_has_quote_or_binder_in(a, renames))
                || hi.as_ref().is_some_and(|b| expr_has_quote_or_binder_in(b, renames))
        }
        ExprKind::RecordUpdate { base, fields } => {
            expr_has_quote_or_binder_in(base, renames)
                || fields.iter().any(|f| expr_has_quote_or_binder_in(&f.expr, renames))
        }
        ExprKind::Match { scrut, motive, arms, eqbind, .. } => {
            expr_has_quote_or_binder_in(scrut, renames)
                || motive.as_ref().is_some_and(|m| expr_has_quote_or_binder_in(m, renames))
                || eqbind.as_deref().is_some_and(conflicts)
                || arms.iter().any(|arm| {
                    arm.binders.iter().any(|p| pattern_names(p).into_iter().any(conflicts))
                        || expr_has_quote_or_binder_in(&arm.body, renames)
                })
        }
        ExprKind::MatchCode { scrut, motive, arms } => {
            expr_has_quote_or_binder_in(scrut, renames)
                || ty_has_quote_or_binder_in(motive, renames)
                || arms.iter().any(|arm| {
                    arm.binders.iter().any(|p| pattern_names(p).into_iter().any(conflicts))
                        || expr_has_quote_or_binder_in(&arm.body, renames)
                })
        }
        ExprKind::Dot { recv, tyargs, args, named, .. } => {
            expr_has_quote_or_binder_in(recv, renames)
                || tyargs.iter().any(|t| ty_has_quote_or_binder_in(t, renames))
                || args.iter().flatten().any(|a| expr_has_quote_or_binder_in(a, renames))
                || named.iter().any(|a| expr_has_quote_or_binder_in(&a.expr, renames))
        }
        ExprKind::RecordLit { tyargs, fields, .. } => {
            tyargs.iter().any(|t| ty_has_quote_or_binder_in(t, renames))
                || fields.iter().any(|f| expr_has_quote_or_binder_in(&f.expr, renames))
        }
        ExprKind::Block(b) => {
            b.stmts.iter().any(|s| match s {
                Stmt::Let { name, ty, expr, .. } => {
                    conflicts(name)
                        || ty.as_ref().is_some_and(|t| ty_has_quote_or_binder_in(t, renames))
                        || expr_has_quote_or_binder_in(expr, renames)
                }
                Stmt::LetRecord { fields, expr, .. } => {
                    expr_has_quote_or_binder_in(expr, renames)
                        || fields.iter().any(|f| pattern_names(&f.pat).into_iter().any(conflicts))
                }
                Stmt::LetCode { name, expr, .. } => {
                    conflicts(name) || expr_has_quote_or_binder_in(expr, renames)
                }
            }) || expr_has_quote_or_binder_in(&b.result, renames)
                || b.ons.iter().any(|on| {
                    matches!(&on.target, heather_syntax::OnTarget::Stmt(t) if ty_has_quote_or_binder_in(t, renames))
                        || expr_has_quote_or_binder_in(&on.expr, renames)
                })
        }
        ExprKind::J { proof, motive, case } => {
            expr_has_quote_or_binder_in(proof, renames)
                || expr_has_quote_or_binder_in(motive, renames)
                || expr_has_quote_or_binder_in(case, renames)
        }
    }
}

fn ty_has_quote_or_binder_in(t: &Ty, renames: &[(String, String)]) -> bool {
    let conflicts = |name: &str| renames.iter().any(|(old, new)| old == name || new == name);
    match &t.kind {
        TyKind::Splice { .. } => true,
        TyKind::Nat | TyKind::Univ { .. } | TyKind::Ctx | TyKind::TyCode { .. } => false,
        TyKind::Eq(a, b) => {
            expr_has_quote_or_binder_in(a, renames) || expr_has_quote_or_binder_in(b, renames)
        }
        TyKind::OfExpr(e) | TyKind::Fin(e) | TyKind::TypeOf(e) => {
            expr_has_quote_or_binder_in(e, renames)
        }
        TyKind::Named { args, .. } => args.iter().any(|a| ty_has_quote_or_binder_in(a, renames)),
        TyKind::Squash(inner) | TyKind::Code { ty: inner, .. } => {
            ty_has_quote_or_binder_in(inner, renames)
        }
        TyKind::Tuple { fields, .. } => {
            fields.iter().any(|f| ty_has_quote_or_binder_in(&f.ty, renames))
        }
        TyKind::Vec { elem, len } => {
            ty_has_quote_or_binder_in(elem, renames) || expr_has_quote_or_binder_in(len, renames)
        }
        TyKind::Fn { binder, dom, cod, .. } => {
            binder.as_deref().is_some_and(conflicts)
                || ty_has_quote_or_binder_in(dom, renames)
                || ty_has_quote_or_binder_in(cod, renames)
        }
    }
}

fn unused_pattern_binders(e: &Expr, _context: ExprContext, _source: &Source<'_>, out: &mut Vec<Finding>) {
    let ExprKind::Match {
        form,
        generated: false,
        arms,
        eqbind,
        ..
    } = &e.kind
    else {
        return;
    };
    if !matches!(form, MatchForm::Match | MatchForm::Split) {
        return;
    }
    for arm in arms {
        let mut uses = BinderUses::default();
        let mut written = Vec::new();
        for (field, pat) in arm.binders.iter().enumerate() {
            uses.bind_pattern(pat, &mut written, arm.ctor == "Succ" && field == 1);
        }
        if let Some(name) = eqbind {
            uses.bind_shadow(name);
        }
        uses.expr(&arm.body);
        // Ambient-context tactics (`omega`, `bv_omega`, `by …`, `known`, …)
        // read named hypotheses from scope without citing them in the AST;
        // rewriting a hypothesis binder to `_` can break the arm.
        if uses.reads_ambient {
            continue;
        }
        for binder in written {
            // Before semantic pattern preparation, a bare nested constructor
            // is represented by the same node as a binder. Constructor names
            // are capitalized by Heather's declaration grammar/style; staying
            // silent on capitalized binders is the conservative side of that
            // erased distinction. Leading `_` also marks an intentionally
            // unnamed/unused binder.
            if binder.name.starts_with('_')
                || binder.name.starts_with('#')
                || binder.name.chars().next().is_some_and(char::is_uppercase)
                || uses.used.contains(&binder.id)
            {
                continue;
            }
            out.push(Finding {
                lint: Lint::UnusedPatternBinder,
                msg: if binder.induction_hypothesis {
                    format!(
                        "induction hypothesis `{}` is not used; write `_` here, or consider whether this proof only needs case analysis",
                        binder.name,
                    )
                } else {
                    format!(
                        "constructor payload `{}` is not used in this arm; write `_` instead",
                        binder.name,
                    )
                },
                span: binder.span,
                fix: Some(crate::LintFix { span: binder.span, replacement: "_".into() }),
            });
        }
    }
}

/// True if `e` has any free occurrence of `name` (respecting shadowing).
pub(crate) fn mentions_binder(e: &Expr, name: &str) -> bool {
    let mut uses = BinderUses::default();
    let id = uses.next_id;
    uses.next_id += 1;
    uses.env.push((name.to_string(), Some(id)));
    uses.expr(e);
    uses.used.contains(&id)
}

fn is_ambient_tactic_name(name: &str) -> bool {
    name == heather_syntax::BY_TACTIC
        || name == heather_syntax::INDUCT_CASES
        || matches!(
            name,
            "omega"
                | "bv_omega"
                | "linarith"
                | "nlinarith"
                | "ring"
                | "positivity"
                | "known"
                | "subst"
                | "decide"
                | "simp_only"
                | "simp_show"
                | "split_all"
                | "cases"
                | "invert"
                | "induct"
        )
}

struct WrittenBinder {
    id: usize,
    name: String,
    span: Span,
    induction_hypothesis: bool,
}

/// A small lexical resolver for linting binding identities. Each environment
/// entry is either a pattern binder's id or `None` for a shadowing binder from
/// a lambda, local declaration, or nested pattern. This is deliberately not a
/// text search: `λ x => x` inside an arm must not make the arm's `x` look used.
#[derive(Default)]
struct BinderUses {
    env: Vec<(String, Option<usize>)>,
    used: std::collections::HashSet<usize>,
    next_id: usize,
    reads_ambient: bool,
}

impl BinderUses {
    fn bind_pattern(
        &mut self,
        pat: &heather_syntax::Pat,
        written: &mut Vec<WrittenBinder>,
        induction_hypothesis: bool,
    ) {
        match pat {
            heather_syntax::Pat::Var { name, span } => {
                let id = self.next_id;
                self.next_id += 1;
                self.env.push((name.clone(), Some(id)));
                written.push(WrittenBinder {
                    id,
                    name: name.clone(),
                    span: *span,
                    induction_hypothesis,
                });
            }
            heather_syntax::Pat::Ctor { args, .. } => {
                for p in args {
                    self.bind_pattern(p, written, false);
                }
            }
            heather_syntax::Pat::Named { pat, .. } => {
                self.bind_pattern(pat, written, induction_hypothesis)
            }
            heather_syntax::Pat::Rest { .. } => {}
        }
    }

    fn bind_shadow(&mut self, name: &str) {
        self.env.push((name.into(), None));
    }

    fn mark(&mut self, name: &str) {
        if let Some((_, Some(id))) = self.env.iter().rev().find(|(bound, _)| bound == name) {
            self.used.insert(*id);
        }
    }

    fn scoped(&mut self, f: impl FnOnce(&mut Self)) {
        let mark = self.env.len();
        f(self);
        self.env.truncate(mark);
    }

    fn ty(&mut self, t: &Ty) {
        match &t.kind {
            TyKind::Nat
            | TyKind::Univ { .. }
            | TyKind::Ctx
            | TyKind::TyCode { .. }
            | TyKind::Splice { .. } => {}
            TyKind::Eq(a, b) => {
                self.expr(a);
                self.expr(b);
            }
            TyKind::OfExpr(e) | TyKind::Fin(e) | TyKind::TypeOf(e) => self.expr(e),
            TyKind::Named { name, args } => {
                self.mark(name);
                args.iter().for_each(|a| self.ty(a));
            }
            TyKind::Squash(inner) => self.ty(inner),
            TyKind::Tuple { fields, .. } => for f in fields { self.ty(&f.ty) },
            TyKind::Vec { elem, len } => {
                self.ty(elem);
                self.expr(len);
            }
            TyKind::Fn {
                binder, dom, cod, ..
            } => {
                self.ty(dom);
                self.scoped(|this| {
                    if let Some(name) = binder {
                        this.bind_shadow(name);
                    }
                    this.ty(cod);
                });
            }
            TyKind::Code { ty, .. } => self.ty(ty),
        }
    }

    fn block(&mut self, b: &Block) {
        self.scoped(|this| {
            for stmt in &b.stmts {
                match stmt {
                    Stmt::Let { name, ty, expr, .. } => {
                        ty.iter().for_each(|t| this.ty(t));
                        this.expr(expr);
                        this.bind_shadow(name);
                    }
                    Stmt::LetRecord { fields, expr, .. } => {
                        this.expr(expr);
                        for f in fields {
                            for name in pattern_names(&f.pat) {
                                this.bind_shadow(name);
                            }
                        }
                    }
                    Stmt::LetCode { name, expr, .. } => {
                        this.expr(expr);
                        this.bind_shadow(name);
                    }
                }
            }
            this.expr(&b.result);
            for on in &b.ons {
                if let heather_syntax::OnTarget::Stmt(t) = &on.target {
                    this.ty(t);
                }
                this.expr(&on.expr);
            }
        });
    }

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Var(name) => {
                self.mark(name);
                if is_ambient_tactic_name(name) {
                    self.reads_ambient = true;
                }
            }
            ExprKind::Hole(_) => {
                self.reads_ambient = true;
            }
            ExprKind::OpSymbol { .. }
            | ExprKind::Univ { .. }
            | ExprKind::Num(_)
            | ExprKind::SuffixedNum { .. }
            | ExprKind::Scaled(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::ByteStr(_)
            | ExprKind::ByteChar(_)
            | ExprKind::ArgSlot(_)
            | ExprKind::Refl
            | ExprKind::AutoRefl => {}
            ExprKind::TyLit(t) => self.ty(t),
            ExprKind::Ascribe { expr, ty } => {
                self.ty(ty);
                self.expr(expr);
            }
            ExprKind::App {
                head, args, named, ..
            } => {
                self.expr(head);
                args.iter().for_each(|a| self.expr(a));
                named.iter().for_each(|a| self.expr(&a.expr));
            }
            ExprKind::TyApp { head, args } => {
                self.expr(head);
                args.iter().for_each(|a| self.ty(a));
            }
            ExprKind::Lam { binders, body } => self.scoped(|this| {
                for binder in binders {
                    binder.ty.iter().for_each(|t| this.ty(t));
                    this.bind_shadow(&binder.name);
                }
                this.expr(body);
            }),
            ExprKind::CollectionLit(xs) => xs.iter().for_each(|x| self.expr(x)),
            ExprKind::Eq(a, b) | ExprKind::Index { recv: a, idx: b } => {
                self.expr(a);
                self.expr(b);
            }
            ExprKind::Slice { recv, lo, hi } => {
                self.expr(recv);
                if let Some(a) = lo { self.expr(a); }
                if let Some(b) = hi { self.expr(b); }
            }
            ExprKind::RecordUpdate { base, fields } => {
                self.expr(base);
                for f in fields {
                    self.expr(&f.expr);
                }
            }
            ExprKind::Match {
                scrut,
                motive,
                arms,
                eqbind,
                ..
            } => {
                self.expr(scrut);
                motive.iter().for_each(|m| self.expr(m));
                for arm in arms {
                    self.scoped(|this| {
                        let mut ignored = Vec::new();
                        arm.binders
                            .iter()
                            .for_each(|p| this.bind_pattern(p, &mut ignored, false));
                        if let Some(name) = eqbind {
                            this.bind_shadow(name);
                        }
                        this.expr(&arm.body);
                    });
                }
            }
            ExprKind::MatchCode {
                scrut,
                motive,
                arms,
            } => {
                self.expr(scrut);
                self.ty(motive);
                for arm in arms {
                    self.scoped(|this| {
                        let mut ignored = Vec::new();
                        arm.binders
                            .iter()
                            .for_each(|p| this.bind_pattern(p, &mut ignored, false));
                        this.expr(&arm.body);
                    });
                }
            }
            ExprKind::Dot {
                recv, tyargs, args, named, ..
            } => {
                self.expr(recv);
                tyargs.iter().for_each(|t| self.ty(t));
                args.iter().flatten().for_each(|a| self.expr(a));
                named.iter().for_each(|a| self.expr(&a.expr));
            }
            ExprKind::RecordLit { tyargs, fields, .. } => {
                tyargs.iter().for_each(|t| self.ty(t));
                fields.iter().for_each(|f| self.expr(&f.expr));
            }
            ExprKind::Block(b) => self.block(b),
            ExprKind::Quote(x) | ExprKind::Splice(x) => self.expr(x),
            ExprKind::J {
                proof,
                motive,
                case,
            } => {
                self.expr(proof);
                self.expr(motive);
                self.expr(case);
            }
        }
    }
}

fn pattern_names(pat: &heather_syntax::Pat) -> Vec<&str> {
    match pat {
        heather_syntax::Pat::Var { name, .. } => vec![name],
        heather_syntax::Pat::Ctor { args, .. } => args.iter().flat_map(pattern_names).collect(),
        heather_syntax::Pat::Named { pat, .. } => pattern_names(pat),
        heather_syntax::Pat::Rest { .. } => Vec::new(),
    }
}

fn stdlib_unicode_spelling(item: &Item, source: &Source<'_>, out: &mut Vec<Finding>) {
    if source.profile != LintProfile::Stdlib {
        return;
    }
    for tok in source.item_tokens(item) {
        let replacement = match (&tok.kind, source.written(tok.span)) {
            (TokKind::Arrow, "->") => Some("→"),
            (TokKind::Iff, "<->") => Some("↔"),
            (TokKind::Turnstile, "|-") => Some("⊢"),
            (TokKind::Ident(name), "fun") if name == "fun" => Some("λ"),
            _ => None,
        };
        if let Some(replacement) = replacement {
            out.push(Finding {
                lint: Lint::StdlibUnicodeSpelling,
                msg: format!(
                    "the standard library uses the canonical Unicode spelling; replace `{}` with `{replacement}`",
                    source.written(tok.span),
                ),
                span: tok.span,
                fix: Some(crate::LintFix {
                    span: tok.span,
                    replacement: replacement.into(),
                }),
            });
        }
    }
}

pub(crate) fn item_span(item: &Item) -> Span {
    item.span()
}

fn find_expr_in_item<'a>(item: &'a Item, span: Span, pred: fn(&Expr) -> bool) -> Option<&'a Expr> {
    find_expr_in_item_any(item, |e| e.span == span && pred(e))
}

fn find_expr_in_item_any<'a>(item: &'a Item, pred: impl Fn(&Expr) -> bool + Copy) -> Option<&'a Expr> {
    match item {
        Item::Decl(d) => find_expr_in_decl(d, pred),
        Item::Inductive(i) => find_expr_in_inductive(i, pred),
        Item::Class(c) => c
            .valparams
            .iter()
            .find_map(|p| find_expr_in_ty(&p.ty, pred))
            .or_else(|| c.extends.iter().find_map(|r| find_expr_in_class_ref(r, pred)))
            .or_else(|| c.fields.iter().find_map(|f| find_expr_in_ty(&f.ty, pred))),
        Item::Instance(i) => i
            .valparams
            .iter()
            .find_map(|p| find_expr_in_ty(&p.ty, pred))
            .or_else(|| find_expr_in_class_ref(&i.class, pred))
            .or_else(|| i.requires.iter().find_map(|p| find_expr_in_ty(&p.ty, pred)))
            .or_else(|| match &i.body {
                InstanceBody::Block(ds) => ds.iter().find_map(|d| find_expr_in_decl(d, pred)),
                InstanceBody::Literal(fs) => fs.iter().find_map(|f| find_expr(&f.expr, pred)),
            }),
        Item::Designation(d) => {
            find_expr_in_ty(&d.carrier, pred).or_else(|| find_expr(&d.op, pred))
        }
        Item::Datarepr(d) => find_expr_in_ty(&d.spec, pred)
            .or_else(|| find_expr_in_datarepr_body(&d.body, pred)),
        Item::Impl(i) => find_expr_in_datarepr_body(&i.body, pred),
        Item::Generate(g) => find_expr(&g.generator, pred),
        Item::Prefixed(p) => {
            find_expr(&p.generator, pred).or_else(|| find_expr_in_decl(&p.decl, pred))
        }
        Item::PrefixedRecord(p) => find_expr(&p.generator, pred)
            .or_else(|| find_expr_in_inductive(&p.record, pred)),
        Item::Import(_) | Item::UseInstance(_) => None,
    }
}

fn find_expr_in_inductive<'a>(
    i: &'a heather_syntax::InductiveDecl,
    pred: impl Fn(&Expr) -> bool + Copy,
) -> Option<&'a Expr> {
    i.valparams
        .iter()
        .find_map(|p| find_expr_in_ty(&p.ty, pred))
        .or_else(|| i.extends.iter().find_map(|r| find_expr_in_class_ref(r, pred)))
        .or_else(|| {
            i.ctors.iter().find_map(|c| {
                c.fields
                    .iter()
                    .find_map(|f| find_expr_in_ty(&f.ty, pred))
                    .or_else(|| c.result.iter().find_map(|e| find_expr(e, pred)))
            })
        })
        .or_else(|| i.index.iter().find_map(|t| find_expr_in_ty(t, pred)))
}

fn find_expr_in_decl<'a>(d: &'a Decl, pred: impl Fn(&Expr) -> bool + Copy) -> Option<&'a Expr> {
    d.params
        .iter()
        .find_map(|p| find_expr_in_ty(&p.ty, pred))
        .or_else(|| find_expr_in_ty(&d.result, pred))
        .or_else(|| {
            if d.kind != DeclKind::Axiom {
                find_expr_in_block(&d.body, pred)
            } else {
                None
            }
        })
}

fn find_expr_in_class_ref<'a>(
    r: &'a ClassRef,
    pred: impl Fn(&Expr) -> bool + Copy,
) -> Option<&'a Expr> {
    r.args
        .iter()
        .find_map(|t| find_expr_in_ty(t, pred))
        .or_else(|| r.index.iter().find_map(|e| find_expr(e, pred)))
}

fn find_expr_in_datarepr_body<'a>(
    body: &'a DatareprBody,
    pred: impl Fn(&Expr) -> bool + Copy,
) -> Option<&'a Expr> {
    match body {
        DatareprBody::Fields(fs) => fs.iter().find_map(|f| find_expr(&f.expr, pred)),
        DatareprBody::Mint(e) => find_expr(e, pred),
    }
}

fn find_expr_in_block<'a>(b: &'a Block, pred: impl Fn(&Expr) -> bool + Copy) -> Option<&'a Expr> {
    for s in &b.stmts {
        let found = match s {
            Stmt::Let { ty: ann, expr: value, .. } => ann
                .as_ref()
                .and_then(|t| find_expr_in_ty(t, pred))
                .or_else(|| find_expr(value, pred)),
            Stmt::LetRecord { expr: value, .. } | Stmt::LetCode { expr: value, .. } => {
                find_expr(value, pred)
            }
        };
        if found.is_some() {
            return found;
        }
    }
    if let Some(found) = find_expr(&b.result, pred) {
        return Some(found);
    }
    for on in &b.ons {
        if let heather_syntax::OnTarget::Stmt(t) = &on.target
            && let Some(found) = find_expr_in_ty(t, pred)
        {
            return Some(found);
        }
        if let Some(found) = find_expr(&on.expr, pred) {
            return Some(found);
        }
    }
    None
}

fn find_expr_in_ty<'a>(t: &'a Ty, pred: impl Fn(&Expr) -> bool + Copy) -> Option<&'a Expr> {
    match &t.kind {
        TyKind::Nat | TyKind::Univ { .. } | TyKind::Ctx | TyKind::TyCode { .. } | TyKind::Splice { .. } => None,
        TyKind::Eq(a, b) => find_expr(a, pred).or_else(|| find_expr(b, pred)),
        TyKind::OfExpr(e) | TyKind::Fin(e) | TyKind::TypeOf(e) => find_expr(e, pred),
        TyKind::Named { args, .. } => args.iter().find_map(|a| find_expr_in_ty(a, pred)),
        TyKind::Squash(inner) | TyKind::Code { ty: inner, .. } => find_expr_in_ty(inner, pred),
        TyKind::Tuple { fields, .. } => fields.iter().find_map(|f| find_expr_in_ty(&f.ty, pred)),
        TyKind::Vec { elem, len } => find_expr_in_ty(elem, pred).or_else(|| find_expr(len, pred)),
        TyKind::Fn { dom, cod, .. } => find_expr_in_ty(dom, pred).or_else(|| find_expr_in_ty(cod, pred)),
    }
}

fn find_expr<'a>(e: &'a Expr, pred: impl Fn(&Expr) -> bool + Copy) -> Option<&'a Expr> {
    if pred(e) {
        return Some(e);
    }
    match &e.kind {
        ExprKind::Var(_)
        | ExprKind::OpSymbol { .. }
        | ExprKind::Univ { .. }
        | ExprKind::Num(_)
        | ExprKind::SuffixedNum { .. }
        | ExprKind::Scaled(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::ByteStr(_)
        | ExprKind::ByteChar(_)
        | ExprKind::ArgSlot(_)
        | ExprKind::Refl
        | ExprKind::AutoRefl
        | ExprKind::Hole(_) => None,
        ExprKind::TyLit(t) => find_expr_in_ty(t, pred),
        ExprKind::Ascribe { expr: e, ty: t } => {
            find_expr_in_ty(t, pred).or_else(|| find_expr(e, pred))
        }
        ExprKind::App { head, args, named, .. } => find_expr(head, pred)
            .or_else(|| args.iter().find_map(|a| find_expr(a, pred)))
            .or_else(|| named.iter().find_map(|a| find_expr(&a.expr, pred))),
        ExprKind::TyApp { head, args } => find_expr(head, pred)
            .or_else(|| args.iter().find_map(|a| find_expr_in_ty(a, pred))),
        ExprKind::Lam { binders, body } => binders
            .iter()
            .filter_map(|b| b.ty.as_ref())
            .find_map(|t| find_expr_in_ty(t, pred))
            .or_else(|| find_expr(body, pred)),
        ExprKind::CollectionLit(xs) => xs.iter().find_map(|x| find_expr(x, pred)),
        ExprKind::Eq(a, b) | ExprKind::Index { recv: a, idx: b } => {
            find_expr(a, pred).or_else(|| find_expr(b, pred))
        }
        ExprKind::Slice { recv, lo, hi } => find_expr(recv, pred)
            .or_else(|| lo.as_ref().and_then(|a| find_expr(a, pred)))
            .or_else(|| hi.as_ref().and_then(|b| find_expr(b, pred))),
        ExprKind::RecordUpdate { base, fields } => find_expr(base, pred)
            .or_else(|| fields.iter().find_map(|f| find_expr(&f.expr, pred))),
        ExprKind::Match { scrut, motive, arms, .. } => find_expr(scrut, pred)
            .or_else(|| motive.as_ref().and_then(|m| find_expr(m, pred)))
            .or_else(|| arms.iter().find_map(|a| find_expr(&a.body, pred))),
        ExprKind::MatchCode { scrut, motive, arms } => find_expr(scrut, pred)
            .or_else(|| find_expr_in_ty(motive, pred))
            .or_else(|| arms.iter().find_map(|a| find_expr(&a.body, pred))),
        ExprKind::Dot { recv, tyargs, args, named, .. } => find_expr(recv, pred)
            .or_else(|| tyargs.iter().find_map(|t| find_expr_in_ty(t, pred)))
            .or_else(|| args.iter().flatten().find_map(|a| find_expr(a, pred)))
            .or_else(|| named.iter().find_map(|a| find_expr(&a.expr, pred))),
        ExprKind::RecordLit { tyargs, fields, .. } => tyargs
            .iter()
            .find_map(|t| find_expr_in_ty(t, pred))
            .or_else(|| fields.iter().find_map(|f| find_expr(&f.expr, pred))),
        ExprKind::Block(b) => find_expr_in_block(b, pred),
        ExprKind::Quote(x) | ExprKind::Splice(x) => find_expr(x, pred),
        ExprKind::J { proof, motive, case } => find_expr(proof, pred)
            .or_else(|| find_expr(motive, pred))
            .or_else(|| find_expr(case, pred)),
    }
}
