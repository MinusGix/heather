//! Mechanical application of structured lint fixes (`heather check --fix`).
//!
//! Each fix carries its own source span and replacement string from the lint
//! that emitted it (`issues/lint-mechanical-fix-mode.md`). Edits for a file
//! are applied in one pass: strictly disjoint edits all land together, a fix
//! strictly contained inside a wider fix is deferred to a follow-up pass, and
//! any partial or conflicting overlap is refused without touching the file.

use heather_elab::LintFix;

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Applied {
    pub(crate) text: String,
    pub(crate) applied: usize,
    pub(crate) skipped_nested: usize,
}

pub(crate) fn apply_fixes(src: &str, fixes: &[LintFix]) -> Result<Applied, String> {
    let mut edits: Vec<&LintFix> = Vec::with_capacity(fixes.len());
    for fix in fixes {
        if fix.span.start > fix.span.end
            || fix.span.end > src.len()
            || !src.is_char_boundary(fix.span.start)
            || !src.is_char_boundary(fix.span.end)
        {
            return Err(format!(
                "invalid fix span {}..{} for source of length {}",
                fix.span.start,
                fix.span.end,
                src.len(),
            ));
        }
        if !edits.iter().any(|e| e.span == fix.span && e.replacement == fix.replacement) {
            edits.push(fix);
        }
    }
    // Sort by start ascending, then end descending so a strictly enclosing fix
    // precedes any fix nested inside it.
    edits.sort_by(|a, b| a.span.start.cmp(&b.span.start).then_with(|| b.span.end.cmp(&a.span.end)));

    let mut selected: Vec<&LintFix> = Vec::with_capacity(edits.len());
    let mut skipped_nested = 0usize;
    for edit in edits {
        if let Some(&prev) = selected.last()
            && edit.span.start < prev.span.end
        {
            if edit.span.end <= prev.span.end && edit.span != prev.span {
                skipped_nested += 1;
                continue;
            }
            return Err(format!(
                "overlapping lint fixes at {}..{} and {}..{}",
                prev.span.start, prev.span.end, edit.span.start, edit.span.end,
            ));
        }
        selected.push(edit);
    }

    let mut out = src.to_string();
    for edit in selected.iter().rev() {
        out.replace_range(edit.span.start..edit.span.end, &edit.replacement);
    }
    Ok(Applied {
        text: out,
        applied: selected.len(),
        skipped_nested,
    })
}

#[cfg(test)]
mod tests {
    use heather_syntax::Span;

    use super::*;

    fn fix(start: usize, end: usize, replacement: &str) -> LintFix {
        LintFix { span: Span { start, end }, replacement: replacement.into() }
    }

    #[test]
    fn applies_disjoint_fixes_and_deduplicates_identical_ones() {
        let src = "fn f(a: Nat) -> Nat { g(a)(0) }";
        let fixes = vec![
            fix(13, 15, "→"),
            fix(13, 15, "→"),
            fix(25, 27, ", "),
        ];
        let res = apply_fixes(src, &fixes).expect("disjoint fixes apply");
        assert_eq!(res.text, "fn f(a: Nat) → Nat { g(a, 0) }");
        assert_eq!(res.applied, 2);
        assert_eq!(res.skipped_nested, 0);
    }

    #[test]
    fn defers_strictly_contained_nested_fix_without_corrupting() {
        let src = "false_elim(absurd(f(a)(b)))";
        let fixes = vec![
            fix(0, src.len(), "absurd(f(a)(b))"),
            fix(21, 23, ", "),
        ];
        let res = apply_fixes(src, &fixes).expect("outer applies, inner defers");
        assert_eq!(res.text, "absurd(f(a)(b))");
        assert_eq!(res.applied, 1);
        assert_eq!(res.skipped_nested, 1);
    }

    #[test]
    fn refuses_partial_or_conflicting_overlaps() {
        let src = "abcdef";
        assert!(apply_fixes(src, &[fix(0, 4, "X"), fix(2, 6, "Y")]).is_err());
        assert!(apply_fixes(src, &[fix(1, 3, "X"), fix(1, 3, "Y")]).is_err());
    }

    #[test]
    fn refuses_out_of_bounds_or_mid_char_spans() {
        let src = "a → b";
        assert!(apply_fixes(src, &[fix(0, 99, "x")]).is_err());
        assert!(apply_fixes(src, &[fix(3, 5, "x")]).is_err());
    }
}
