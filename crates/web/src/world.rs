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
//! // @introduces match, add_comm        ← new here: no earlier level may write them
//! // @forbid rewrite                    ← not in this level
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
//!
//! **Restrictions** are on the words a body writes, as the lexer reads them
//! (comments and strings are not words): a form (`match`, `rewrite`,
//! `calc`, `by`, `λ`, which `fun` and `⊢` also spell) or a name (a lemma, a
//! constructor, a field). A word some level `@introduces` is unavailable
//! before it, and a level's own `@forbid` holds for it alone, as a level
//! titled "No induction needed" forbids `match`. A body that writes one is
//! not a solution, and the report says where and which level introduces it.

use heather_syntax::ast::Span;
use heather_syntax::lexer::{TokKind, lex_while};
use heather_syntax::{Item, parse_file};

use crate::json::Json;

/// What a world file holds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct World {
    pub title: String,
    pub intro: String,
    /// The modules its leading `import` lines name. An import of another
    /// world is what makes this world build on it: the page draws the
    /// worlds as a graph by these edges, and a level here can use every
    /// lemma of a world it imports.
    pub imports: Vec<String>,
    pub levels: Vec<Level>,
    /// The declarations outside the levels, in file order: the given code.
    pub given: Vec<Given>,
}

/// A declaration of a world's given code: what the player is handed rather
/// than proves.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Given {
    /// `theorem`, `axiom`, `fn`, `inductive` or `record`.
    pub kind: &'static str,
    pub name: String,
    /// The words a body writes to use it: its name, and an inductive's
    /// constructors.
    pub words: Vec<String>,
    /// One line: a lemma's statement; a definition whole when it is one
    /// line, else its first line without the `{`.
    pub signature: String,
    /// The declaration as written (given code is at the top level).
    pub source: String,
    /// The first level it is in scope for (every level from there on): it
    /// is in the code before that level's statement.
    pub level: usize,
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
    /// The words this level introduces: no earlier level may write them.
    pub introduces: Vec<String>,
    /// The words a body may not write here, each with the title of the
    /// later level that introduces it, or `None` where this level forbids
    /// it itself.
    pub forbidden: Vec<(String, Option<String>)>,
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
            introduces: Vec::new(),
            forbidden: Vec::new(),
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
            } else if let Some(list) = comment.strip_prefix("@introduces") {
                level.introduces.extend(words(list, i + 1)?);
                in_hint = false;
            } else if let Some(list) = comment.strip_prefix("@forbid") {
                level.forbidden.extend(words(list, i + 1)?.into_iter().map(|w| (w, None)));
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
        levels.push((opened, level));
    }
    // What a level may not write: its own `@forbid`, and every word a later
    // level introduces.
    let mut introduced_at: Vec<(String, usize)> = Vec::new();
    for (k, (line, level)) in levels.iter().enumerate() {
        for word in &level.introduces {
            if introduced_at.iter().any(|(w, _)| w == word) {
                return Err(WorldError { line: *line, msg: format!("`{word}` is introduced by two levels") });
            }
            if level.forbidden.iter().any(|(w, _)| w == word) {
                return Err(WorldError { line: *line, msg: format!("the level both introduces and forbids `{word}`") });
            }
            introduced_at.push((word.clone(), k));
        }
    }
    let titles: Vec<String> = levels.iter().map(|(_, level)| level.title.clone()).collect();
    let mut levels: Vec<Level> = levels.into_iter().map(|(_, level)| level).collect();
    for (k, level) in levels.iter_mut().enumerate() {
        for (word, at) in &introduced_at {
            if *at > k && !level.forbidden.iter().any(|(w, _)| w == word) {
                level.forbidden.push((word.clone(), Some(titles[*at].clone())));
            }
        }
    }
    let imports = heather_syntax::leading_imports(src)
        .into_iter()
        .map(|i| i.module)
        .filter(|m| m != heather_elab::PRELUDE_MODULE)
        .collect();
    let given = given_code(src, &levels);
    Ok(World { title, intro: join_paragraph(&intro), imports, levels, given })
}

/// The declarations of `src` that are not levels'. A file that does not
/// parse has none here: the checker reports it.
fn given_code(src: &str, levels: &[Level]) -> Vec<Given> {
    let Ok(file) = parse_file(src) else { return Vec::new() };
    let mut out = Vec::new();
    for item in &file.items {
        // Where a declaration's body starts: a lemma is shown by its
        // statement alone.
        let mut body_at = None;
        let (kind, name, words) = match item {
            Item::Decl(d) => {
                body_at = Some(d.body.span.start);
                let kind = match d.kind {
                    heather_syntax::ast::DeclKind::Fn => "fn",
                    heather_syntax::ast::DeclKind::Theorem => "theorem",
                    heather_syntax::ast::DeclKind::Axiom => "axiom",
                };
                (kind, d.name.clone(), vec![d.name.clone()])
            }
            Item::Inductive(i) => {
                let mut words = vec![i.name.clone()];
                words.extend(i.ctors.iter().map(|c| c.name.clone()).filter(|c| *c != i.name));
                (if i.is_record { "record" } else { "inductive" }, i.name.clone(), words)
            }
            _ => continue,
        };
        if levels.iter().any(|l| l.name == name) {
            continue;
        }
        let span = item.span();
        // In scope for a level when it is in the code before the statement.
        let level = levels.iter().position(|l| l.prefix.len() > span.start).unwrap_or(levels.len());
        if level == levels.len() {
            continue; // after the last level: no level sees it
        }
        let text = &src[span.start..span.end.min(src.len())];
        let head = body_at.filter(|&b| b > span.start && b <= span.end).map(|b| src[span.start..b].trim_end());
        let signature = match (kind, head, text.split_once('\n')) {
            ("theorem" | "axiom", Some(head), _) => head.split_whitespace().collect::<Vec<_>>().join(" "),
            (_, _, None) => text.trim().to_string(),
            (_, _, Some((first, _))) => first.trim_end().trim_end_matches('{').trim_end().to_string(),
        };
        out.push(Given { kind, name, words, signature, source: text.to_string(), level });
    }
    out
}

/// The words of an `@introduces` or `@forbid` mark: comma-separated, each
/// a name or a keyword, backquotes allowed; `fun` and `⊢` are `λ`.
fn words(list: &str, line: usize) -> Result<Vec<String>, WorldError> {
    let mut out = Vec::new();
    for word in list.split(',') {
        let word = word.trim().trim_matches('`');
        let word = match word {
            "fun" | "⊢" | "|-" => "λ",
            w => w,
        };
        let plain = word.chars().next().is_some_and(|c| c.is_alphabetic() || c == '_')
            && word.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '\'');
        if !(plain || word == "λ") {
            return Err(WorldError { line, msg: format!("`{word}` is not a word a body can write (a name, a keyword, or `λ`)") });
        }
        out.push(word.to_string());
    }
    Ok(out)
}

/// The words `src` writes, as restrictions read them, with their spans. A
/// text that does not lex is the checker's to report: its words up to the
/// error are still read.
pub fn words_of(src: &str) -> Vec<(Span, String)> {
    lex_while(src, |_| true).into_iter().filter_map(|token| Some((token.span, word_of(&token.kind)?.to_string()))).collect()
}

/// The word a token is, for restrictions: an identifier (keywords are
/// identifiers to the lexer) or the lambda, in each of its spellings.
fn word_of(token: &TokKind) -> Option<&str> {
    match token {
        TokKind::Ident(name) if name == "fun" => Some("λ"),
        TokKind::Ident(name) => Some(name),
        TokKind::Lambda | TokKind::Turnstile => Some("λ"),
        _ => None,
    }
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

    /// Where `body` writes a word this level does not allow, each with why:
    /// byte spans within `body`.
    pub fn restriction_errors(&self, body: &str) -> Vec<(Span, String)> {
        if self.forbidden.is_empty() {
            return Vec::new();
        }
        words_of(body)
            .into_iter()
            .filter_map(|(span, word)| {
                let (_, by) = self.forbidden.iter().find(|(w, _)| *w == word)?;
                let why = match by {
                    Some(level) => format!("`{word}` is not available yet: the level \"{level}\" introduces it"),
                    None => format!("`{word}` is not allowed in this level"),
                };
                Some((span, why))
            })
            .collect()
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
            ("introduces", Json::Arr(self.introduces.iter().map(Json::str).collect())),
            (
                "forbidden",
                Json::Arr(
                    self.forbidden
                        .iter()
                        .map(|(word, by)| Json::Obj(vec![("word", Json::str(word)), ("introduced_by", Json::opt_str(by.as_deref()))]))
                        .collect(),
                ),
            ),
        ])
    }
}

impl Given {
    pub fn to_json(&self) -> Json {
        Json::Obj(vec![
            ("kind", Json::str(self.kind)),
            ("name", Json::str(&self.name)),
            ("words", Json::Arr(self.words.iter().map(Json::str).collect())),
            ("signature", Json::str(&self.signature)),
            ("source", Json::str(&self.source)),
            ("level", Json::Num(self.level as u64)),
        ])
    }
}

impl World {
    pub fn to_json(&self) -> Json {
        Json::Obj(vec![
            ("title", Json::str(&self.title)),
            ("intro", Json::str(&self.intro)),
            ("imports", Json::Arr(self.imports.iter().map(Json::str).collect())),
            ("given", Json::Arr(self.given.iter().map(Given::to_json).collect())),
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

    const RESTRICTED: &str = "inductive B { T, F }\n\n// @level One\n// @forbid refl\ntheorem a(): T = T {\n    refl\n}\n\n// @level Two\n// @introduces `match`, fun\ntheorem b(): T = T {\n    refl\n}\n\n// @level Three\ntheorem c(): T = T {\n    refl\n}\n";

    #[test]
    fn a_word_is_forbidden_before_the_level_that_introduces_it() {
        let w = parse_world(RESTRICTED).unwrap();
        let [one, two, three] = &w.levels[..] else { panic!("three levels") };
        assert_eq!(two.introduces, ["match", "λ"]);
        let by_two = Some("Two".to_string());
        assert_eq!(
            one.forbidden,
            [("refl".to_string(), None), ("match".to_string(), by_two.clone()), ("λ".to_string(), by_two)]
        );
        assert!(two.forbidden.is_empty() && three.forbidden.is_empty());
    }

    #[test]
    fn restrictions_read_words_not_text() {
        let w = parse_world(RESTRICTED).unwrap();
        let one = &w.levels[0];
        // In a comment, a string, or inside a longer name, it is not the word.
        assert!(one.restriction_errors("// refl\nrefl_like(\"refl\")").is_empty());
        let errors = one.restriction_errors("x => match x {}\nrefl");
        let words: Vec<_> = errors.iter().map(|(span, why)| (span.start, why.as_str())).collect();
        assert_eq!(
            words,
            [
                (5, "`match` is not available yet: the level \"Two\" introduces it"),
                (16, "`refl` is not allowed in this level")
            ]
        );
        // Every spelling of the lambda is the lambda.
        for body in ["λ x => x", "fun x => x", "x ⊢ x"] {
            let errors = one.restriction_errors(body);
            assert_eq!(errors.len(), 1, "{body}");
            assert!(errors[0].1.starts_with("`λ` is not available yet"), "{body}");
        }
        // A body that stops lexing is still read up to there.
        assert_eq!(one.restriction_errors("refl \"unclosed").len(), 1);
    }

    #[test]
    fn restriction_marks_are_checked() {
        let twice = "// @level A\n// @introduces rewrite\ntheorem a(): T = T {\n}\n// @level B\n// @introduces rewrite\ntheorem b(): T = T {\n}\n";
        assert!(parse_world(twice).unwrap_err().msg.contains("introduced by two levels"));
        let both = "// @level A\n// @introduces rewrite\n// @forbid rewrite\ntheorem a(): T = T {\n}\n";
        assert!(parse_world(both).unwrap_err().msg.contains("both introduces and forbids"));
        let junk = "// @level A\n// @forbid a b\ntheorem a(): T = T {\n}\n";
        assert!(parse_world(junk).unwrap_err().msg.contains("not a word"));
    }
}
