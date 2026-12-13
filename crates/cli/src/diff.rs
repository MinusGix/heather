//! A unified diff of two texts, line by line, for `heather fix --diff`
//! (docs/infrastructure/cli-design.md §3).
//!
//! Fixes are local edits, so the lines the two texts share at either end
//! are set aside first and the longest common subsequence is taken over
//! what is left; hunks keep three lines of context, as `diff -u` does.

const CONTEXT: usize = 3;

/// `--- a/<path>`, `+++ b/<path>`, then the hunks; empty when the texts are
/// the same.
pub fn unified(old: &str, new: &str, path: &str) -> String {
    if old == new {
        return String::new();
    }
    let a: Vec<&str> = old.split_inclusive('\n').collect();
    let b: Vec<&str> = new.split_inclusive('\n').collect();
    let ops = edits(&a, &b);
    let mut out = format!("--- a/{path}\n+++ b/{path}\n");
    // Hunks: runs of edits whose context windows touch.
    let changed: Vec<usize> = ops.iter().enumerate().filter(|(_, op)| !matches!(op, Op::Same(..))).map(|(i, _)| i).collect();
    let mut i = 0;
    while i < changed.len() {
        let start = changed[i].saturating_sub(CONTEXT);
        let mut end = changed[i];
        while i + 1 < changed.len() && changed[i + 1] <= end + 2 * CONTEXT + 1 {
            i += 1;
            end = changed[i];
        }
        let end = (end + CONTEXT + 1).min(ops.len());
        let hunk = &ops[start..end];
        let (a_start, b_start) = position(&ops[..start]);
        let a_len = hunk.iter().filter(|op| !matches!(op, Op::Add(_))).count();
        let b_len = hunk.iter().filter(|op| !matches!(op, Op::Del(_))).count();
        out.push_str(&format!("@@ -{} +{} @@\n", range(a_start, a_len), range(b_start, b_len)));
        for op in hunk {
            let (mark, line) = match op {
                Op::Same(l) => (' ', *l),
                Op::Del(l) => ('-', *l),
                Op::Add(l) => ('+', *l),
            };
            out.push(mark);
            out.push_str(line);
            if !line.ends_with('\n') {
                out.push_str("\n\\ No newline at end of file\n");
            }
        }
        i += 1;
    }
    out
}

#[derive(Debug)]
enum Op<'a> {
    Same(&'a str),
    Del(&'a str),
    Add(&'a str),
}

/// One-based start lines of the texts after `ops`.
fn position(ops: &[Op]) -> (usize, usize) {
    let a = ops.iter().filter(|op| !matches!(op, Op::Add(_))).count();
    let b = ops.iter().filter(|op| !matches!(op, Op::Del(_))).count();
    (a + 1, b + 1)
}

/// `start,len`, as `diff -u` writes it: an empty range starts on the line
/// before.
fn range(start: usize, len: usize) -> String {
    match len {
        0 => format!("{},0", start - 1),
        1 => format!("{start}"),
        n => format!("{start},{n}"),
    }
}

fn edits<'a>(a: &[&'a str], b: &[&'a str]) -> Vec<Op<'a>> {
    let prefix = a.iter().zip(b).take_while(|(x, y)| x == y).count();
    let suffix = a[prefix..].iter().rev().zip(b[prefix..].iter().rev()).take_while(|(x, y)| x == y).count();
    let (am, bm) = (&a[prefix..a.len() - suffix], &b[prefix..b.len() - suffix]);
    let mut ops: Vec<Op> = a[..prefix].iter().map(|l| Op::Same(l)).collect();
    // The longest common subsequence of the middles, by its length table.
    let (n, m) = (am.len(), bm.len());
    let mut len = vec![0u32; (n + 1) * (m + 1)];
    for i in (0..n).rev() {
        for j in (0..m).rev() {
            len[i * (m + 1) + j] = if am[i] == bm[j] {
                len[(i + 1) * (m + 1) + j + 1] + 1
            } else {
                len[(i + 1) * (m + 1) + j].max(len[i * (m + 1) + j + 1])
            };
        }
    }
    let (mut i, mut j) = (0, 0);
    while i < n || j < m {
        if i < n && j < m && am[i] == bm[j] {
            ops.push(Op::Same(am[i]));
            i += 1;
            j += 1;
        } else if j < m && (i == n || len[i * (m + 1) + j + 1] > len[(i + 1) * (m + 1) + j]) {
            ops.push(Op::Add(bm[j]));
            j += 1;
        } else {
            ops.push(Op::Del(am[i]));
            i += 1;
        }
    }
    ops.extend(a[a.len() - suffix..].iter().map(|l| Op::Same(l)));
    ops
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_changed_line_is_one_hunk_with_its_context() {
        let old = "a\nb\nc\nd\ne\nf\ng\nh\n";
        let new = "a\nb\nc\nd\nE\nf\ng\nh\n";
        assert_eq!(unified(old, new, "x.hthr"), "--- a/x.hthr\n+++ b/x.hthr\n@@ -2,7 +2,7 @@\n b\n c\n d\n-e\n+E\n f\n g\n h\n");
    }

    #[test]
    fn far_apart_changes_are_two_hunks_and_an_insertion_counts_from_the_line_before() {
        let old: String = (1..=20).map(|i| format!("{i}\n")).collect();
        let new = old.replacen("2\n", "two\n", 1).replacen("19\n", "19\nnew\n", 1);
        let diff = unified(&old, &new, "f");
        assert!(diff.contains("@@ -1,5 +1,5 @@\n 1\n-2\n+two\n 3\n"), "{diff}");
        assert!(diff.contains("@@ -17,4 +17,5 @@\n 17\n 18\n 19\n+new\n 20\n"), "{diff}");
        assert_eq!(unified(&old, &old, "f"), "");
        assert_eq!(unified("", "a\n", "f"), "--- a/f\n+++ b/f\n@@ -0,0 +1 @@\n+a\n");
    }
}
