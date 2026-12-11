//! Tutorial worlds: a Heather file whose comments mark out levels
//! (docs/infrastructure/web-build-design.md §Worlds).
//!
//! A world is an ordinary `.hthr` file — `heather check` checks it, and the
//! reference solutions in it are what make it check — so a world is written,
//! formatted and tested with the tools every other Heather file is. The marks
//! are comments, so the checker never sees them:
//!
//! ```text
//! //! # Title of the world
//! //! Introduction, any number of `//!` lines (Markdown).
//!
//! inductive MyNat { Z, S(MyNat) }       ← code outside a level: given to the player
//!
//! // @level The title of a level
//! // Its introduction, any number of plain comment lines (Markdown).
//! // @hint One hint per mark, shown one at a time; plain comment lines
//! // right after it continue it.
//! // @starter ?goal                     ← the body the editor starts from (default `?goal`)
//! theorem zero_add(n: MyNat): add(Z, n) = n {
//!     …the reference solution…
//! }                                     ← a line that is exactly `}` ends the level
//! ```
//!
//! The declaration after a level's comments is its statement: its header runs
//! from that line to the first line ending in `{`. The player writes the body
//! only, and a level is checked as everything before its header (the given
//! code and every earlier level, with the reference solutions), the header,
//! the player's body, and `}`.

use heather_syntax::{Item, parse_file};

use crate::json::Json;

/// What a world file holds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct World {
    pub title: String,
    pub intro: String,
    pub levels: Vec<Level>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Level {
    /// The declaration's name: what a later level calls the lemma.
    pub name: String,
    pub title: String,
    pub intro: String,
    pub hints: Vec<String>,
    /// The body the editor opens with.
    pub starter: String,
    /// The source before the header: what the level is checked after.
    pub prefix: String,
    /// The declaration's header, through its opening `{`.
    pub header: String,
    /// The reference solution: the lines between the header and the `}`.
    pub solution: String,
}

/// A world file that does not follow the format, at a 1-based line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorldError {
    pub line: usize,
    pub msg: String,
}

impl std::fmt::Display for WorldError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "line {}: {}", self.line, self.msg)
    }
}

const DEFAULT_STARTER: &str = "?goal";

/// The keywords a level's statement may open with.
const DECLARATION_HEADS: &[&str] = &["theorem ", "fn ", "def "];

pub fn parse_world(src: &str) -> Result<World, WorldError> {
    // Byte offset of each line's start, so a prefix is a slice of `src`.
    let lines: Vec<(usize, &str)> = {
        let mut at = 0;
        src.split_inclusive('\n')
            .map(|line| {
                let start = at;
                at += line.len();
                (start, line.strip_suffix('\n').unwrap_or(line).trim_end_matches('\r'))
            })
            .collect()
    };
    let mut title = String::new();
    let mut intro = Vec::new();
    let mut levels = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        let (_, line) = lines[i];
        if let Some(rest) = line.strip_prefix("//!") {
            let rest = rest.strip_prefix(' ').unwrap_or(rest);
            match rest.strip_prefix("# ") {
                Some(t) if title.is_empty() => title = t.trim().to_string(),
                _ => intro.push(rest.to_string()),
            }
            i += 1;
            continue;
        }
        let Some(level_title) = line.strip_prefix("// @level") else {
            i += 1;
            continue;
        };
        let opened = i + 1;
        let mut level = Level {
            name: String::new(),
            title: level_title.trim().to_string(),
            intro: String::new(),
            hints: Vec::new(),
            starter: DEFAULT_STARTER.to_string(),
            prefix: String::new(),
            header: String::new(),
            solution: String::new(),
        };
        let mut level_intro = Vec::new();
        // Whether the line before was a hint's, which a plain line continues.
        let mut in_hint = false;
        i += 1;
        // The level's comments, up to its declaration.
        while i < lines.len() {
            let (_, line) = lines[i];
            let Some(comment) = line.strip_prefix("//") else { break };
            let comment = comment.strip_prefix(' ').unwrap_or(comment);
            if let Some(hint) = comment.strip_prefix("@hint") {
                level.hints.push(hint.trim().to_string());
                in_hint = true;
            } else if let Some(starter) = comment.strip_prefix("@starter") {
                level.starter = starter.trim().to_string();
                in_hint = false;
            } else if comment.starts_with('@') {
                return Err(WorldError { line: i + 1, msg: format!("unknown mark `{}`", comment.split_whitespace().next().unwrap_or(comment)) });
            } else if in_hint && !comment.trim().is_empty() {
                let hint = level.hints.last_mut().expect("a hint before");
                hint.push(' ');
                hint.push_str(comment.trim());
            } else {
                in_hint = false;
                level_intro.push(comment.to_string());
            }
            i += 1;
        }
        level.intro = join_paragraph(&level_intro);
        let Some(&(header_at, head)) = lines.get(i) else {
            return Err(WorldError { line: opened, msg: "a level with no declaration after it".into() });
        };
        if !DECLARATION_HEADS.iter().any(|kw| head.starts_with(kw)) {
            return Err(WorldError {
                line: i + 1,
                msg: format!("a level's statement must start a line with one of {DECLARATION_HEADS:?}, found `{head}`"),
            });
        }
        level.name = declaration_name(head).ok_or_else(|| WorldError { line: i + 1, msg: "the declaration has no name".into() })?;
        level.prefix = src[..header_at].to_string();
        // The header: through the first line that ends in `{`.
        let mut header = Vec::new();
        loop {
            let Some(&(_, line)) = lines.get(i) else {
                return Err(WorldError { line: opened, msg: "the statement never opens its body with a `{` at a line's end".into() });
            };
            header.push(line);
            i += 1;
            if line.trim_end().ends_with('{') {
                break;
            }
        }
        level.header = header.join("\n");
        // The body: up to a line that is exactly `}`.
        let mut body = Vec::new();
        loop {
            let Some(&(_, line)) = lines.get(i) else {
                return Err(WorldError { line: opened, msg: "the level's body never closes with a line that is exactly `}`".into() });
            };
            i += 1;
            if line == "}" {
                break;
            }
            body.push(line);
        }
        level.solution = dedent(&body);
        levels.push(level);
    }
    Ok(World { title, intro: join_paragraph(&intro), levels })
}

/// The name a `theorem`/`fn`/`def` line declares.
fn declaration_name(head: &str) -> Option<String> {
    let rest = DECLARATION_HEADS.iter().find_map(|kw| head.strip_prefix(kw))?;
    let name: String = rest.chars().take_while(|c| c.is_alphanumeric() || matches!(c, '_' | ':' | '\'')).collect();
    (!name.is_empty()).then_some(name)
}

/// Comment lines as Markdown: kept as written, blank edges trimmed.
fn join_paragraph(lines: &[String]) -> String {
    lines.join("\n").trim().to_string()
}

/// A body without its common indentation, as the player's editor shows it.
fn dedent(lines: &[&str]) -> String {
    let indent = lines
        .iter()
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.len() - l.trim_start().len())
        .min()
        .unwrap_or(0);
    lines
        .iter()
        .map(|l| if l.len() >= indent { &l[indent..] } else { l.trim_start() })
        .collect::<Vec<_>>()
        .join("\n")
}

impl Level {
    /// The source a level is checked as, and the byte offset at which the
    /// player's body starts in it.
    pub fn assemble(&self, body: &str) -> (String, usize) {
        let mut text = String::with_capacity(self.prefix.len() + self.header.len() + body.len() + 4);
        text.push_str(&self.prefix);
        text.push_str(&self.header);
        text.push('\n');
        let at = text.len();
        text.push_str(body);
        text.push_str("\n}\n");
        (text, at)
    }

    /// Why a body is not a solution of this level even if it checks: it
    /// must stay inside the one declaration, so that nothing it writes (an
    /// `axiom`, another declaration, an `import`) is outside the statement.
    pub fn shape_error(&self, text: &str) -> Option<String> {
        let header_at = self.prefix.len();
        let file = parse_file(text).ok()?;
        let mut after = file.items.iter().filter(|item| item.span().start >= header_at);
        let ok = match (after.next(), after.next()) {
            (Some(Item::Decl(decl)), None) => decl.name == self.name || decl.name.ends_with(&format!("::{}", self.name)),
            _ => false,
        };
        let imports_moved = file.items.iter().any(|item| matches!(item, Item::Import(i) if i.span.start >= header_at));
        (!ok || imports_moved).then(|| format!("a solution is the body of `{}` only: it may not close the statement or add declarations", self.name))
    }

    pub fn to_json(&self) -> Json {
        Json::Obj(vec![
            ("name", Json::str(&self.name)),
            ("title", Json::str(&self.title)),
            ("intro", Json::str(&self.intro)),
            ("hints", Json::Arr(self.hints.iter().map(Json::str).collect())),
            ("starter", Json::str(&self.starter)),
            ("prefix", Json::str(&self.prefix)),
            ("header", Json::str(&self.header)),
            ("solution", Json::str(&self.solution)),
        ])
    }
}

impl World {
    pub fn to_json(&self) -> Json {
        Json::Obj(vec![
            ("title", Json::str(&self.title)),
            ("intro", Json::str(&self.intro)),
            ("levels", Json::Arr(self.levels.iter().map(Level::to_json).collect())),
        ])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const WORLD: &str = "//! # Tiny\n//! Hello.\n\ninductive B { T, F }\n\n// @level First\n// Prove it.\n// @hint Try\n// `refl`.\ntheorem t_eq(): T = T {\n    refl\n}\n\n// @level Second\n// @starter refl\ntheorem f_eq():\n    F = F {\n    refl\n}\n";

    #[test]
    fn levels_are_read_with_prefix_header_and_solution() {
        let w = parse_world(WORLD).unwrap();
        assert_eq!(w.title, "Tiny");
        assert_eq!(w.intro, "Hello.");
        assert_eq!(w.levels.len(), 2);
        let first = &w.levels[0];
        assert_eq!(first.name, "t_eq");
        assert_eq!(first.title, "First");
        assert_eq!(first.intro, "Prove it.");
        assert_eq!(first.hints, vec!["Try `refl`."]);
        assert_eq!(first.starter, "?goal");
        assert_eq!(first.header, "theorem t_eq(): T = T {");
        assert_eq!(first.solution, "refl");
        assert!(first.prefix.ends_with("// @hint Try\n// `refl`.\n"));
        let second = &w.levels[1];
        assert_eq!(second.header, "theorem f_eq():\n    F = F {");
        assert_eq!(second.starter, "refl");
        assert!(second.prefix.contains("theorem t_eq(): T = T {\n    refl\n}"));
    }

    #[test]
    fn assembled_body_sits_at_the_reported_offset() {
        let w = parse_world(WORLD).unwrap();
        let (text, at) = w.levels[0].assemble("refl");
        assert_eq!(&text[at..at + 4], "refl");
        assert!(text.ends_with("refl\n}\n"));
    }

    #[test]
    fn a_body_that_closes_the_statement_is_not_a_solution() {
        let w = parse_world(WORLD).unwrap();
        let level = &w.levels[0];
        assert_eq!(level.shape_error(&level.assemble("refl").0), None);
        let (cheat, _) = level.assemble("cheat()\n}\naxiom cheat(): T = T;\nfn pad() -> B {\n    T");
        assert!(level.shape_error(&cheat).is_some());
    }

    #[test]
    fn malformed_worlds_name_the_line() {
        let err = parse_world("// @level X\nnot a declaration\n").unwrap_err();
        assert_eq!(err.line, 2);
        let err = parse_world("// @level X\ntheorem a(): T = T {\n    refl\n").unwrap_err();
        assert!(err.msg.contains("never closes"), "{err}");
        let err = parse_world("// @level X\n// @bogus\ntheorem a(): T = T {\n}\n").unwrap_err();
        assert!(err.msg.contains("unknown mark"), "{err}");
    }
}
