//! What a check found wrong, in all files.
//!
//! A module that fails doesn't end a check. The ones that don't import it go on, and
//! [editor::every_error] looks for the other errors in it.
use super::{editor, files, io};
use std::collections::{BTreeMap, BTreeSet};

/// A broken file near the root of the library can have thousands of errors.
const SHOWN: usize = 100;

#[derive(Clone, Debug, Default)]
struct Failed {
    /// With their places in front.
    errors: Vec<String>,
    /// What was left out, since it uses something with an error.
    notes: Vec<String>,
}

/// The files with errors, those with imports first.
#[derive(Clone, Debug, Default)]
pub struct Failures {
    files: Vec<(String, Failed)>,
    /// Files that weren't checked, since they import one of those.
    waiting: BTreeSet<String>,
}

/// Just the first error, for whoever has room for one.
impl std::fmt::Display for Failures {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.files.iter().flat_map(|(_, file)| &file.errors).next().map_or("the check failed", String::as_str))
    }
}
impl std::error::Error for Failures {}

fn count(n: usize, what: &str) -> String { format!("{n} {what}{}", if n == 1 { "" } else { "s" }) }

/// `a`, `b` and 3 more.
fn list(names: &[String]) -> String {
    let shown = if names.len() > 6 { 5 } else { names.len() };
    let mut parts: Vec<_> = names[..shown].iter().map(|name| format!("`{name}`")).collect();
    if shown < names.len() { parts.push(format!("{} more", names.len() - shown)) }
    let last = parts.pop().unwrap();
    if parts.is_empty() { last } else { format!("{} and {last}", parts.join(", ")) }
}

impl Failures {
    /// The error that ended a module. If a second check found `none`, the first
    /// one can't be right, and nobody should look for the reason in the file.
    pub(super) fn one(label: &str, error: String, none: bool) -> Self {
        let notes = if none { vec![format!("{label}: note: a second check, on one thread, finds no error in this file. So this is a mistake in Heather and not in the file. Please report it")] } else { vec![] };
        Self { files: vec![(label.to_owned(), Failed { errors: vec![error], notes })], waiting: BTreeSet::new() }
    }

    pub(super) fn add(&mut self, label: &str, source: &str, found: &editor::Mistakes) {
        let errors = found.errors.iter().map(|d| files::diagnostic_with_notes(label, source, d.span, &d.message, &d.notes)).collect();
        // By what they are about, in the order of the text.
        let mut left: BTreeMap<(u32, &str), Vec<String>> = BTreeMap::new();
        for (name, (span, broken)) in &found.left_out { left.entry((span.start, broken)).or_default().push(name.clone()) }
        let notes = left.iter().map(|((at, broken), names)| {
            let (line, column) = files::position(source, *at as usize);
            let (was, they) = if names.len() == 1 { ("was", "it uses") } else { ("were", "they use") };
            format!("{label}:{line}:{column}: note: {} {was} not checked, since {they} `{broken}`", list(names))
        }).collect();
        self.files.push((label.to_owned(), Failed { errors, notes }))
    }

    pub(super) fn wait(&mut self, label: &str) { self.waiting.insert(label.to_owned()); }

    /// What several checks found. They may have files in common.
    pub fn join(&mut self, other: Self) {
        for (label, file) in other.files {
            if !self.files.iter().any(|f| f.0 == label) { self.files.push((label, file)) }
        }
        self.waiting.extend(other.waiting);
    }

    /// The same without a word about a file that nobody wrote.
    pub fn without(mut self, label: &str) -> Self { self.waiting.remove(label); self }

    pub fn is_empty(&self) -> bool { self.files.is_empty() }

    /// The labels of files that failed checking.
    pub fn failed_files(&self) -> Vec<&str> { self.files.iter().map(|(label, _)| label.as_str()).collect() }

    /// Every error, and at the end how many there are.
    pub fn report(&self) -> String {
        let errors: usize = self.files.iter().map(|f| f.1.errors.len()).sum();
        let mut left = SHOWN;
        let mut out: Vec<String> = Vec::new();
        for (_, file) in &self.files {
            out.extend(file.errors.iter().take(left).cloned());
            if left >= file.errors.len() { out.extend(file.notes.iter().cloned()) }
            left = left.saturating_sub(file.errors.len());
        }
        let mut last = format!("{} in {}", count(errors, "error"), count(self.files.len(), "file"));
        if errors > SHOWN { last += &format!(", of which these are the first {SHOWN}") }
        if !self.waiting.is_empty() {
            let (was, they) = if self.waiting.len() == 1 { ("was", "it imports") } else { ("were", "they import") };
            last += &format!(". {} {was} not checked, since {they} one with errors", count(self.waiting.len(), "other file"));
        }
        if errors > 1 || !self.waiting.is_empty() { out.push(last) }
        out.join("\n")
    }
}

/// What a failed check found, or the reason why there was none.
pub fn failures(e: io::Error) -> Result<Failures, String> {
    let text = e.to_string();
    e.into_inner().and_then(|e| e.downcast::<Failures>().ok()).map_or(Err(text), |found| Ok(*found))
}
