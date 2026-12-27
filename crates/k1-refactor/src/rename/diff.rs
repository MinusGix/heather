/// Simple deterministic unified diff (3 lines of context) for `--diff`.
pub(super) fn render_unified_diff(label: &str, old: &str, new: &str) -> String {
    let old_lines: Vec<&str> = old.lines().collect();
    let new_lines: Vec<&str> = new.lines().collect();

    // LCS-based diff ops.
    let ops = diff_lines(&old_lines, &new_lines);
    let mut changed_indices = Vec::new();
    for (idx, op) in ops.iter().enumerate() {
        if !matches!(op, DiffOp::Equal(_)) {
            changed_indices.push(idx);
        }
    }
    if changed_indices.is_empty() {
        return String::new();
    }

    let context = 3usize;
    let mut hunks: Vec<(usize, usize)> = Vec::new();
    for idx in changed_indices {
        let start = idx.saturating_sub(context);
        let end = (idx + context + 1).min(ops.len());
        if let Some(last) = hunks.last_mut()
            && start <= last.1
        {
            last.1 = last.1.max(end);
        } else {
            hunks.push((start, end));
        }
    }

    let mut out = format!("--- a/{label}\n+++ b/{label}\n");
    for (h_start, h_end) in hunks {
        let mut old_start = 1usize;
        let mut new_start = 1usize;
        for op in &ops[..h_start] {
            match op {
                DiffOp::Equal(_) => {
                    old_start += 1;
                    new_start += 1;
                }
                DiffOp::Delete(_) => old_start += 1,
                DiffOp::Insert(_) => new_start += 1,
            }
        }
        let mut old_count = 0usize;
        let mut new_count = 0usize;
        for op in &ops[h_start..h_end] {
            match op {
                DiffOp::Equal(_) => {
                    old_count += 1;
                    new_count += 1;
                }
                DiffOp::Delete(_) => old_count += 1,
                DiffOp::Insert(_) => new_count += 1,
            }
        }
        out.push_str(&format!(
            "@@ -{old_start},{old_count} +{new_start},{new_count} @@\n"
        ));
        for op in &ops[h_start..h_end] {
            match op {
                DiffOp::Equal(l) => {
                    out.push(' ');
                    out.push_str(l);
                    out.push('\n');
                }
                DiffOp::Delete(l) => {
                    out.push('-');
                    out.push_str(l);
                    out.push('\n');
                }
                DiffOp::Insert(l) => {
                    out.push('+');
                    out.push_str(l);
                    out.push('\n');
                }
            }
        }
    }
    out
}

#[derive(Clone, Copy)]
pub(super) enum DiffOp<'a> {
    Equal(&'a str),
    Delete(&'a str),
    Insert(&'a str),
}

pub(super) fn diff_lines<'a>(old: &[&'a str], new: &[&'a str]) -> Vec<DiffOp<'a>> {
    // Strip common prefix and suffix first to keep DP tiny even on large files.
    let prefix = old.iter().zip(new).take_while(|(a, b)| a == b).count();
    let old_rem = &old[prefix..];
    let new_rem = &new[prefix..];
    let suffix = old_rem
        .iter()
        .rev()
        .zip(new_rem.iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    let old_mid = &old_rem[..old_rem.len() - suffix];
    let new_mid = &new_rem[..new_rem.len() - suffix];

    let mut ops = Vec::with_capacity(old.len() + new.len());
    for &l in &old[..prefix] {
        ops.push(DiffOp::Equal(l));
    }

    let m = old_mid.len();
    let n = new_mid.len();
    if m * n <= 400_000 {
        let mut dp = vec![0u32; (m + 1) * (n + 1)];
        let idx = |i: usize, j: usize| i * (n + 1) + j;
        for i in (0..m).rev() {
            for j in (0..n).rev() {
                dp[idx(i, j)] = if old_mid[i] == new_mid[j] {
                    dp[idx(i + 1, j + 1)] + 1
                } else {
                    dp[idx(i + 1, j)].max(dp[idx(i, j + 1)])
                };
            }
        }
        let (mut i, mut j) = (0, 0);
        while i < m && j < n {
            if old_mid[i] == new_mid[j] {
                ops.push(DiffOp::Equal(old_mid[i]));
                i += 1;
                j += 1;
            } else if dp[idx(i + 1, j)] >= dp[idx(i, j + 1)] {
                ops.push(DiffOp::Delete(old_mid[i]));
                i += 1;
            } else {
                ops.push(DiffOp::Insert(new_mid[j]));
                j += 1;
            }
        }
        while i < m {
            ops.push(DiffOp::Delete(old_mid[i]));
            i += 1;
        }
        while j < n {
            ops.push(DiffOp::Insert(new_mid[j]));
            j += 1;
        }
    } else {
        for &l in old_mid {
            ops.push(DiffOp::Delete(l));
        }
        for &l in new_mid {
            ops.push(DiffOp::Insert(l));
        }
    }

    for &l in &old[old.len() - suffix..] {
        ops.push(DiffOp::Equal(l));
    }
    ops
}
