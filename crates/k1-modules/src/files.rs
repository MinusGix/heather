//! Resolve one entry's reachable source snapshot in import order.
//! Module paths select files. Namespaces are declared in the files themselves.
use heather_k1::hash::HashMap;
use heather_syntax_v2::{self as syntax, Item, Span};
use std::{
    fs,
    path::{Path, PathBuf},
};

pub struct Source {
    pub path: PathBuf,
    pub text: String,
    pub name: String,
    pub imports: Vec<String>,
}

struct Frame {
    file: Source,
    pending: std::vec::IntoIter<(PathBuf, Span)>,
}

fn module_name(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .with_extension("")
        .to_string_lossy()
        .replace(std::path::MAIN_SEPARATOR, "::")
}

fn frame(root: &Path, path: PathBuf, text: String) -> Result<Frame, String> {
    if text.len() > u32::MAX as usize {
        return Err(format!(
            "{}: source exceeds 32-bit span limit",
            path.display()
        ));
    }
    let ast = syntax::parse_imports(&text);
    let label = label(&path);
    if let Some(e) = ast.errors.first() {
        let message = e.describe(&text);
        return Err(diagnostic(&label, &text, e.span, &message));
    }
    let mut pending = Vec::new();
    for &id in &ast.roots {
        let Item::Import(parts) = &ast[id].kind.item else {
            continue;
        };
        let span = ast[id].span;
        let names: Vec<_> = parts.iter().map(|n| ast[n.kind]).collect();
        let mut target = root.to_owned();
        let mut rest = names.as_slice();
        if matches!(rest.first(), Some(&"self" | &"super")) {
            target = path.parent().unwrap().to_owned();
            if let ["self", tail @ ..] = rest {
                rest = tail;
            }
            while let ["super", tail @ ..] = rest {
                if target == root || !target.pop() {
                    return Err(diagnostic(&label, &text, span, "import escapes root"));
                }
                rest = tail;
            }
        }
        if rest.is_empty() {
            return Err(diagnostic(
                &label,
                &text,
                span,
                "expected module after relative prefix",
            ));
        }
        target.extend(rest);
        target.set_extension("hthr");
        let fail = |reason: String| {
            diagnostic(
                &label,
                &text,
                span,
                &format!(
                    "cannot import {} ({}): {reason}{}",
                    names.join("::"),
                    target.display(),
                    if names[0] == "std" {
                        "\nPass `--root lib` to import Heather's library from a checkout"
                    } else { "" }
                ),
            )
        };
        let resolved = target.canonicalize().map_err(|e| fail(e.to_string()))?;
        if !resolved.starts_with(root) {
            return Err(fail("import escapes root".into()));
        }
        pending.push((resolved, span));
    }
    let name = module_name(root, &path);
    Ok(Frame {
        file: Source {
            path,
            text,
            name,
            imports: Vec::new(),
        },
        pending: pending.into_iter(),
    })
}

fn canonical(path: &Path) -> Result<PathBuf, String> {
    path.canonicalize()
        .map_err(|e| format!("{}: {e}", path.display()))
}

/// The entry is a filesystem path. Bare imports start at root, which defaults
/// to the entry directory. Canonical paths coalesce symlink and relative aliases.
pub fn discover(entry: &Path, root: Option<&Path>, text: String) -> Result<Vec<Source>, String> {
    let entry = canonical(entry)?;
    let root = match root {
        Some(dir) => canonical(dir)?,
        None => entry.parent().ok_or("expected entry file")?.to_owned(),
    };
    let mut found = Search::new(root)?;
    let first = frame(&found.root, entry, text)?;
    found.visit(first)?;
    Ok(found.order)
}

/// Several entries under one root, as one list. Each file is read once.
pub fn discover_all(entries: &[&Path], root: &Path) -> Result<Vec<Source>, String> {
    let mut found = Search::new(canonical(root)?)?;
    let root = &found.root;
    let frames = super::schedule::map(entries, |entry| {
        let text = fs::read_to_string(entry).map_err(|e| format!("{}: {e}", entry.display()))?;
        frame(root, canonical(entry)?, text)
    });
    // The first error is the one that reading them in turn would find.
    let mut first = None;
    let mut order = Vec::new();
    for frame in frames {
        match frame {
            Ok(frame) => {
                order.push(frame.file.path.clone());
                found.read.insert(frame.file.path.clone(), frame);
            }
            Err(e) => { first = Some(e); break }
        }
    }
    for path in order {
        // Another entry may have imported it.
        if let Some(frame) = found.read.remove(&path) { found.visit(frame)? }
    }
    first.map_or(Ok(found.order), Err)
}

struct Search {
    root: PathBuf,
    /// Entries that nothing has imported so far.
    read: HashMap<PathBuf, Frame>,
    /// The place on the stack, or nothing once the file is in `order`.
    visited: HashMap<PathBuf, Option<usize>>,
    order: Vec<Source>,
}

impl Search {
    fn new(root: PathBuf) -> Result<Self, String> {
        if !root.is_dir() {
            return Err(format!("{}: expected a directory", root.display()));
        }
        Ok(Self { root, read: HashMap::default(), visited: HashMap::default(), order: Vec::new() })
    }

    fn visit(&mut self, entry: Frame) -> Result<(), String> {
        self.visited.insert(entry.file.path.clone(), Some(0));
        let mut stack = vec![entry];
        while let Some(top) = stack.last_mut() {
            let Some((path, span)) = top.pending.next() else {
                let file = stack.pop().unwrap().file;
                self.visited.insert(file.path.clone(), None);
                self.order.push(file);
                continue;
            };
            let name = module_name(&self.root, &path);
            top.file.imports.push(name.clone());
            match self.visited.get(&path) {
                Some(None) => continue,
                Some(Some(index)) => {
                    let mut chain: Vec<_> = stack[*index..]
                        .iter()
                        .map(|f| f.file.name.as_str())
                        .collect();
                    chain.push(&name);
                    let file = &stack.last().unwrap().file;
                    return Err(diagnostic(
                        &label(&file.path),
                        &file.text,
                        span,
                        &format!("import cycle: {}", chain.join(" -> ")),
                    ));
                }
                None => {
                    let child = match self.read.remove(&path) {
                        Some(frame) => frame,
                        None => {
                            let text = fs::read_to_string(&path).map_err(|e| {
                                diagnostic(
                                    &label(&top.file.path),
                                    &top.file.text,
                                    span,
                                    &format!("cannot read {}: {e}", path.display()),
                                )
                            })?;
                            frame(&self.root, path.clone(), text)?
                        }
                    };
                    self.visited.insert(path, Some(stack.len()));
                    stack.push(child);
                }
            }
        }
        Ok(())
    }
}

/// Prefer a path relative to the working directory.
pub fn label(path: &Path) -> String {
    std::env::current_dir()
        .ok()
        .and_then(|dir| dir.canonicalize().ok())
        .and_then(|dir| path.strip_prefix(dir).ok().map(Path::to_owned))
        .unwrap_or_else(|| path.to_owned())
        .to_string_lossy()
        .into_owned()
}

/// Further lines of the message, such as a goal and its context, follow the
/// excerpt so that the location and its source stay together.
pub fn diagnostic(path: &str, source: &str, span: Span, message: &str) -> String {
    let (message, details) = message
        .split_once('\n')
        .map_or((message, String::new()), |(m, rest)| (m, format!("\n{rest}")));
    let start = source.floor_char_boundary(span.start as usize);
    let before = &source[..start];
    let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
    let prefix = before.rsplit('\n').next().unwrap();
    let col = prefix.chars().count() + 1;
    let text = source[start - prefix.len()..].lines().next().unwrap_or("");
    let pad: String = prefix
        .chars()
        .map(|c| if c == '\t' { c } else { ' ' })
        .collect();
    let end = source.floor_char_boundary(span.end as usize).max(start);
    let width = source[start..end]
        .lines()
        .next()
        .unwrap_or("")
        .chars()
        .count()
        .max(1);
    format!(
        "{path}:{line}:{col}: error: {message}\n{text}\n{pad}{}{details}",
        "^".repeat(width)
    )
}
