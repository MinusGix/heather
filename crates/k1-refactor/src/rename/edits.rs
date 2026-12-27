use super::*;

/// Rewrite unambiguous identifier occurrences in `//` line comments within `range`
/// (skipping all code & string tokens).
pub(super) fn comment_edits_in_range(
    text: &str,
    ast: &Ast<'_>,
    range: Span,
    replacements: &BTreeMap<String, String>,
) -> Vec<TextEdit> {
    let mut edits = Vec::new();
    // Collect gaps between tokens where `//` comments can live.
    let mut cursor = range.start as usize;
    let limit = (range.end as usize).min(text.len());
    let mut gaps: Vec<(usize, usize)> = Vec::new();
    for tok in &ast.tokens {
        if tok.kind == Kind::Eof {
            break;
        }
        let s = tok.span.start as usize;
        let e = tok.span.end as usize;
        if e <= cursor {
            continue;
        }
        if s >= limit {
            break;
        }
        if s > cursor {
            gaps.push((cursor, s.min(limit)));
        }
        cursor = e.max(cursor);
    }
    if cursor < limit {
        gaps.push((cursor, limit));
    }

    let is_word = |c: char| heather_syntax_v2::in_name(c) || c == ':' || c == '\'';
    for (gap_start, gap_end) in gaps {
        let slice = &text[gap_start..gap_end];
        let mut rel = 0usize;
        while let Some(found) = slice[rel..].find("//") {
            let line_start = rel + found + 2;
            let line_end = slice[line_start..]
                .find('\n')
                .map_or(slice.len(), |n| line_start + n);
            let comment = &slice[line_start..line_end];
            let mut word_start: Option<usize> = None;
            for (i, c) in comment.char_indices().chain(std::iter::once((comment.len(), '\0'))) {
                if c != '\0' && is_word(c) {
                    word_start.get_or_insert(i);
                } else if let Some(ws) = word_start.take() {
                    let raw = &comment[ws..i];
                    let trimmed = raw.trim_matches(':');
                    if !trimmed.is_empty()
                        && let Some(new_word) = replacements.get(trimmed)
                    {
                        let lead = raw.len() - raw.trim_start_matches(':').len();
                        let abs_start = gap_start + line_start + ws + lead;
                        let abs_end = abs_start + trimmed.len();
                        if trimmed != new_word {
                            edits.push(TextEdit {
                                span: Span {
                                    start: abs_start as u32,
                                    end: abs_end as u32,
                                },
                                new_text: new_word.clone(),
                            });
                        }
                    }
                }
            }
            rel = line_end;
        }
    }
    edits
}

pub(super) fn finalize_plan(
    snapshot: &WorkspaceSnapshot,
    raw_edits: BTreeMap<PathBuf, Vec<TextEdit>>,
    mut warnings: Vec<String>,
    mut summary: RenameSummary,
) -> Result<RefactorPlan, RefactorError> {
    let mut final_edits: BTreeMap<PathBuf, Vec<TextEdit>> = BTreeMap::new();
    for (path, mut edits) in raw_edits {
        let original = snapshot.file_text(&path).unwrap_or("");
        // Drop no-op edits.
        edits.retain(|e| {
            let cur = original.get(e.span.start as usize..e.span.end as usize);
            cur != Some(e.new_text.as_str())
        });
        edits.sort_by(|a, b| {
            (a.span.start, a.span.end, &a.new_text).cmp(&(b.span.start, b.span.end, &b.new_text))
        });
        edits.dedup();
        // Verify non-overlapping spans.
        for pair in edits.windows(2) {
            let (a, b) = (&pair[0], &pair[1]);
            if a.span.end > b.span.start
                || (a.span == b.span && a.new_text != b.new_text)
            {
                return Err(RefactorError::ConflictingEdits {
                    path: path.clone(),
                    first: a.span,
                    second: b.span,
                });
            }
        }
        if !edits.is_empty() {
            summary.edits_count += edits.len();
            summary.files_modified += 1;
            final_edits.insert(path, edits);
        }
    }
    warnings.sort();
    warnings.dedup();
    Ok(RefactorPlan {
        edits: final_edits,
        warnings,
        summary,
    })
}

/// Apply sorted, non-overlapping byte-span edits to `original`.
pub fn apply_edits_to_str(original: &str, edits: &[TextEdit]) -> Result<String, RefactorError> {
    let mut sorted = edits.to_vec();
    sorted.sort_by_key(|e| (e.span.start, e.span.end));
    let mut out = String::with_capacity(original.len());
    let mut cursor = 0usize;
    for e in &sorted {
        let start = e.span.start as usize;
        let end = e.span.end as usize;
        if start < cursor || end < start || end > original.len() {
            return Err(RefactorError::ConflictingEdits {
                path: PathBuf::new(),
                first: Span {
                    start: cursor as u32,
                    end: cursor as u32,
                },
                second: e.span,
            });
        }
        out.push_str(&original[cursor..start]);
        out.push_str(&e.new_text);
        cursor = end;
    }
    out.push_str(&original[cursor..]);
    Ok(out)
}

impl RefactorPlan {
    /// Preview the edited text of a single file without touching disk.
    pub fn preview_file(&self, path: &Path, original: &str) -> Result<String, RefactorError> {
        match self.edits.get(path) {
            Some(edits) => apply_edits_to_str(original, edits),
            None => Ok(original.to_owned()),
        }
    }

    /// Render a standard unified diff across all modified files.
    pub fn unified_diff(&self, snapshot: &WorkspaceSnapshot) -> Result<String, RefactorError> {
        let mut out = String::new();
        for (path, edits) in &self.edits {
            let original = snapshot
                .file_text(path)
                .ok_or_else(|| RefactorError::Io(format!("{}: missing original text", path.display())))?;
            let updated = apply_edits_to_str(original, edits)?;
            if original == updated {
                continue;
            }
            let lbl = files::label(path);
            out.push_str(&render_unified_diff(&lbl, original, &updated));
        }
        Ok(out)
    }

    /// Apply all planned edits to disk. Refuses to partially write if any file
    /// fails to read or preview.
    pub fn apply(&self) -> Result<(), RefactorError> {
        let mut prepared: Vec<(&Path, String)> = Vec::with_capacity(self.edits.len());
        for (path, edits) in &self.edits {
            let original = fs::read_to_string(path)
                .map_err(|e| RefactorError::Io(format!("{}: {e}", path.display())))?;
            let updated = apply_edits_to_str(&original, edits)?;
            prepared.push((path.as_path(), updated));
        }
        for (path, updated) in prepared {
            fs::write(path, updated)
                .map_err(|e| RefactorError::Io(format!("{}: {e}", path.display())))?;
        }
        Ok(())
    }
}
