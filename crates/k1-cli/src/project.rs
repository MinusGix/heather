//! A project is a folder with a `heather.toml` and Heather files under `src`.
//! This finds the project that a command is about, and reads its `heather.toml`.
use super::{Args, library};
use heather_k1_modules::files::{self, Roots, diagnostic, label, nearest};
use heather_syntax_v2::Span;
use std::{collections::BTreeMap, env, fs, path::{Path, PathBuf}};

pub const FILE: &str = "heather.toml";
const VERSION: &str = env!("CARGO_PKG_VERSION");

/// Text from `heather.toml` and where it is, for messages about it.
pub struct Text { pub text: String, span: Span }

pub struct Project {
    pub dir: PathBuf,
    pub name: String,
    /// The functions for `heather build`, as `module::function`.
    pub exports: Vec<Text>,
    /// The profile that `heather build` chooses by: a name, or a file beside `heather.toml`.
    pub processor: Option<Text>,
    source: String,
}

enum Value { Text(Text), List(Vec<Text>) }
struct Entry { table: String, key: Text, value: Value }
type Refused<T> = Result<T, (Span, String)>;

/// The small part of TOML that a project needs: tables, and keys with a text
/// or a list of texts.
struct Toml<'a> { source: &'a str, at: usize }

impl<'a> Toml<'a> {
    fn rest(&self) -> &'a str { &self.source[self.at..] }
    fn span(&self, start: usize) -> Span { Span { start: start as u32, end: self.at as u32 } }
    fn here(&self) -> Span {
        let width = self.rest().chars().next().filter(|c| *c != '\n').map_or(0, char::len_utf8);
        Span { start: self.at as u32, end: (self.at + width) as u32 }
    }
    fn eat(&mut self, c: char) -> bool {
        let found = self.rest().starts_with(c);
        if found { self.at += c.len_utf8() }
        found
    }
    fn skip(&mut self, wanted: impl Fn(char) -> bool) -> &'a str {
        let rest = self.rest();
        let taken = &rest[..rest.find(|c| !wanted(c)).unwrap_or(rest.len())];
        self.at += taken.len();
        taken
    }
    fn blank(&mut self) { self.skip(|c| c == ' ' || c == '\t'); }
    /// Spaces, line ends and comments.
    fn gap(&mut self) {
        loop {
            self.skip(char::is_whitespace);
            if !self.rest().starts_with('#') { break }
            self.skip(|c| c != '\n');
        }
    }
    fn word(&mut self) -> Text {
        let start = self.at;
        let text = self.skip(|c| c.is_alphanumeric() || matches!(c, '_' | '-' | '.')).to_owned();
        Text { text, span: self.span(start) }
    }
    fn text(&mut self) -> Refused<Text> {
        let start = self.at;
        if !self.eat('"') { return Err((self.here(), "expected text in double quotes".into())) }
        let text = self.skip(|c| !matches!(c, '"' | '\\' | '\n')).to_owned();
        if !self.eat('"') { return Err((self.here(), "expected `\"` at the end of the text".into())) }
        Ok(Text { text, span: self.span(start) })
    }
    fn value(&mut self) -> Refused<Value> {
        if !self.eat('[') { return self.text().map(Value::Text) }
        let mut list = Vec::new();
        loop {
            self.gap();
            if self.eat(']') { return Ok(Value::List(list)) }
            list.push(self.text()?);
            self.gap();
            if !self.eat(',') && !self.rest().starts_with(']') { return Err((self.here(), "expected `,` or `]`".into())) }
        }
    }
    fn entries(&mut self) -> Refused<Vec<Entry>> {
        let mut found: Vec<Entry> = Vec::new();
        let mut table = String::new();
        loop {
            self.gap();
            if self.rest().is_empty() { return Ok(found) }
            if self.eat('[') {
                let name = self.word();
                if !self.eat(']') { return Err((self.here(), "expected `]`".into())) }
                if !matches!(&*name.text, "package" | "build") {
                    return Err((name.span, format!("unknown table `[{}]`\n{FILE} has `[package]` and `[build]`.", name.text)))
                }
                table = name.text
            } else {
                let key = self.word();
                if key.text.is_empty() { return Err((self.here(), "expected a key, such as `name`, or a table, such as `[package]`".into())) }
                if table.is_empty() { return Err((key.span, format!("`{}` is before the first table\nPut `[package]` above it.", key.text))) }
                if found.iter().any(|e| e.table == table && e.key.text == key.text) {
                    return Err((key.span, format!("`{}` is there twice", key.text)))
                }
                self.blank();
                if !self.eat('=') { return Err((self.here(), "expected `=`".into())) }
                self.blank();
                let value = self.value()?;
                found.push(Entry { table: table.clone(), key, value })
            }
            self.blank();
            if !self.rest().starts_with(['\n', '\r', '#']) && !self.rest().is_empty() {
                return Err((self.here(), "expected the end of the line".into()))
            }
        }
    }
}

/// `0.1` accepts every 0.1 release, and `0.1.2` only that one.
fn accepts(wanted: &str, version: &str) -> Option<bool> {
    let numbers = |text: &str| text.split('.').map(|n| n.parse::<u64>().ok()).collect::<Option<Vec<_>>>();
    let (wanted, version) = (numbers(wanted)?, numbers(version)?);
    (wanted.len() <= 3).then(|| version.starts_with(&wanted))
}

fn is_name(name: &str) -> bool {
    !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_'))
}

fn read(source: &str) -> Refused<(String, Vec<Text>, Option<Text>)> {
    let entries = Toml { source, at: 0 }.entries()?;
    // A project for another version may use keys that this one doesn't know,
    // so its version is the first thing to say.
    for entry in &entries {
        if let ("package", "heather", Value::Text(wanted)) = (&*entry.table, &*entry.key.text, &entry.value) {
            match accepts(&wanted.text, VERSION) {
                Some(true) => {}
                Some(false) => return Err((wanted.span, format!(
                    "this project is for Heather {}, and this is Heather {VERSION}\nInstall Heather {}, or change this line to \"{VERSION}\" and see what `heather check` finds.",
                    wanted.text, wanted.text))),
                None => return Err((wanted.span, "expected a version such as \"0.1.2\", or \"0.1\" for every 0.1 release".into())),
            }
        }
    }
    let (mut name, mut exports, mut processor) = (None, Vec::new(), None);
    for Entry { table, key, value } in entries {
        match (&*table, &*key.text, value) {
            ("package", "name", Value::Text(text)) => {
                if !is_name(&text.text) { return Err((text.span, "a project's name has only letters, digits, `-` and `_`".into())) }
                name = Some(text.text)
            }
            ("package", "heather", Value::Text(_)) => {}
            ("build", "exports", Value::List(list)) => exports = list,
            ("build", "processor", Value::Text(text)) => processor = Some(text),
            ("package", "name" | "heather", _) => return Err((key.span, format!("`{}` takes one text, such as {} = \"…\"", key.text, key.text))),
            ("build", "processor", _) => return Err((key.span, "`processor` takes one text, such as processor = \"processor.toml\"".into())),
            ("build", "exports", _) => return Err((key.span, "`exports` takes a list, such as exports = [\"main::sum\"]".into())),
            _ => {
                let known: &[&str] = if table == "package" { &["name", "heather"] } else { &["exports", "processor"] };
                let hint = match nearest(&key.text, known.iter().copied()) {
                    Some(near) => format!("Did you mean `{near}`?"),
                    None => format!("`[{table}]` has {}.", known.iter().map(|k| format!("`{k}`")).collect::<Vec<_>>().join(" and ")),
                };
                return Err((key.span, format!("unknown key `{}`\n{hint}", key.text)))
            }
        }
    }
    let name = name.ok_or_else(|| (Span { start: 0, end: 0 }, "the project has no name\nAdd `name = \"…\"` under `[package]`.".to_owned()))?;
    Ok((name, exports, processor))
}

/// The nearest folder with a `heather.toml`, from this one up.
pub fn folder(from: &Path) -> Option<PathBuf> {
    let from = from.canonicalize().ok()?;
    from.ancestors().find(|dir| dir.join(FILE).is_file()).map(Path::to_owned)
}

pub fn here() -> Result<PathBuf, String> { env::current_dir().map_err(|e| format!("cannot read the working directory: {e}")) }

impl Project {
    pub fn find(from: &Path) -> Result<Option<Self>, String> {
        let Some(dir) = folder(from) else { return Ok(None) };
        let file = dir.join(FILE);
        let source = fs::read_to_string(&file).map_err(|e| format!("{}: {e}", label(&file)))?;
        match read(&source) {
            Ok((name, exports, processor)) => Ok(Some(Self { dir, name, exports, processor, source })),
            Err((span, message)) => Err(diagnostic(&label(&file), &source, span, &message)),
        }
    }

    pub fn src(&self) -> PathBuf { self.dir.join("src") }
    /// Everything that Heather writes. Deleting it loses nothing.
    pub fn target(&self) -> PathBuf { self.dir.join("target") }

    /// A message about a line of `heather.toml`.
    pub fn refuse(&self, at: &Text, message: &str) -> String {
        diagnostic(&label(&self.dir.join(FILE)), &self.source, at.span, message)
    }

    pub fn roots(&self) -> Result<Roots, String> {
        let (src, library) = (self.src(), library::find());
        if !src.is_dir() { return Err(self.no_files()) }
        // `std::list` must not depend on which of two files is found first.
        if let Ok(library) = &library {
            let taken = |file: &fs::DirEntry| {
                let path = file.path();
                let name = path.with_extension("").file_name()?.to_str()?.to_owned();
                (library.join(&name).is_dir() && (path.is_dir() || path.extension().is_some_and(|x| x == "hthr"))).then_some((path, name))
            };
            let entries = fs::read_dir(&src).map_err(|e| format!("{}: {e}", label(&src)))?;
            if let Some((path, name)) = entries.flatten().find_map(|file| taken(&file)) {
                return Err(format!("{}: `{name}` is a part of Heather's library, so a project can't use the name. Rename it.", label(&path)))
            }
        }
        Roots::new(&src, &library)
    }

    fn no_files(&self) -> String {
        let src = label(&self.src());
        let stray = fs::read_dir(&self.dir).into_iter().flatten().flatten().map(|file| file.path())
            .find(|path| path.extension().is_some_and(|x| x == "hthr"));
        match stray {
            Some(path) => format!("{src} has no .hthr files, and that is where a project keeps them. Move {} there.", label(&path)),
            None => format!("{src} has no .hthr files. Write one there, such as {src}/main.hthr."),
        }
    }
}

/// Files that are checked together, and where their imports start.
pub struct Work {
    pub project: Option<Project>,
    pub roots: Roots,
    pub files: Vec<String>,
}

pub const NO_PROJECT: &str = "there is no heather.toml in this folder or above it, so this is not a Heather project.\nStart one with `heather new <name>`, or with `heather init` in this folder.";

/// The project that a command without files is about.
pub fn current() -> Result<Project, String> {
    Project::find(&here()?)?.ok_or_else(|| NO_PROJECT.to_owned())
}

/// The folder of a file, which decides the project it belongs to.
fn beside(file: &str) -> Result<PathBuf, String> {
    let path = Path::new(file).canonicalize().map_err(|e| format!("{file}: {e}"))?;
    Ok(path.parent().unwrap_or(&path).to_owned())
}

/// Where the imports of a file in no project start. A file of a library, such as
/// the one of a checkout, is known by its path there, and imports from the same
/// library.
pub fn alone(dir: &Path) -> Result<Roots, String> {
    let start = dir.ancestors().find(|dir| library::is_library(dir)).unwrap_or(dir);
    Roots::new(start, &library::find())
}

/// Without files, all files under `src` of the project around the working
/// directory. With `--root`, imports start there and projects don't matter.
pub fn work(args: &Args) -> Result<Vec<Work>, String> {
    if let Some(root) = args.get("--root") {
        let roots = Roots::new(Path::new(root), &library::find())?;
        return Ok(vec![Work { project: None, roots, files: args.files()? }])
    }
    if args.paths.is_empty() {
        let project = current().map_err(|e| if e == NO_PROJECT { format!("{e}\nTo check a file that is in no project, name it: `heather check file.hthr`.") } else { e })?;
        let roots = project.roots()?;
        let files = Args::collect(&project.src())?;
        if files.is_empty() { return Err(project.no_files()) }
        return Ok(vec![Work { project: Some(project), roots, files }])
    }
    let mut projects: BTreeMap<PathBuf, Vec<String>> = BTreeMap::new();
    let mut work = Vec::new();
    for file in args.files()? {
        let dir = beside(&file)?;
        match folder(&dir) {
            Some(project) => projects.entry(project).or_default().push(file),
            None => work.push(Work { project: None, roots: alone(&dir)?, files: vec![file] }),
        }
    }
    for (dir, files) in projects {
        let project = Project::find(&dir)?.ok_or(NO_PROJECT)?;
        work.push(Work { roots: project.roots()?, project: Some(project), files })
    }
    Ok(work)
}

impl Work {
    /// Everything that these files need, imports first. An import that leads
    /// nowhere is an error of the file that has it.
    pub fn sources(&self) -> Result<Vec<files::Source>, String> {
        files::discover_every(&self.files.iter().map(Path::new).collect::<Vec<_>>(), self.roots.clone())
    }
    pub fn cache(&self) -> Option<PathBuf> { self.project.as_ref().map(|project| project.target().join("cache")) }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn refused(source: &str) -> String {
        let (span, message) = read(source).err().unwrap();
        diagnostic("heather.toml", source, span, &message)
    }

    #[test]
    fn versions() {
        for (wanted, version, answer) in [("0.1.2", "0.1.2", Some(true)), ("0.1", "0.1.9", Some(true)), ("0", "0.1.9", Some(true)),
            ("0.1.2", "0.1.3", Some(false)), ("0.1", "0.10.0", Some(false)), ("^0.1", "0.1.0", None), ("", "0.1.0", None), ("0.1.2.3", "0.1.2", None)] {
            assert_eq!(accepts(wanted, version), answer, "{wanted} {version}")
        }
    }

    #[test]
    fn a_whole_file() {
        let source = "# ours\n[package]\nname = \"a-b\" # short\n\n[build]\nexports = [\n  \"main::f\", # one\n  \"util::g\",\n]\nprocessor = \"mine.toml\"\n";
        let (name, exports, processor) = read(source).ok().unwrap();
        assert_eq!(processor.map(|p| p.text).as_deref(), Some("mine.toml"));
        assert_eq!((&*name, exports.iter().map(|e| &*e.text).collect::<Vec<_>>()), ("a-b", vec!["main::f", "util::g"]));
    }

    #[test]
    fn mistakes_say_what_to_write() {
        for (source, line, said) in [
            ("[package]\nnane = \"a\"", "2:1", "unknown key `nane`\nnane = \"a\"\n^^^^\nDid you mean `name`?"),
            ("[package]\nlicence = \"a\"", "2:1", "`[package]` has `name` and `heather`."),
            ("[package]\nname = a", "2:8", "expected text in double quotes"),
            ("[package]\nname = \"a", "2:10", "expected `\"` at the end"),
            ("[package]\nname = \"a b\"", "2:8", "only letters, digits, `-` and `_`"),
            ("[package]\nname = [\"a\"]", "2:1", "`name` takes one text"),
            ("[package]\nname = \"a\" \"b\"", "2:12", "expected the end of the line"),
            ("[package]\nname = \"a\"\nname = \"b\"", "3:1", "`name` is there twice"),
            ("[package]\nheather = \"^1\"", "2:11", "\"0.1\" for every 0.1 release"),
            ("[package]\n", "1:1", "Add `name = \"…\"` under `[package]`."),
            ("[build]\nexports = \"main::f\"", "2:1", "`exports` takes a list"),
            ("[build]\nexports = [\"a\" \"b\"]", "2:16", "expected `,` or `]`"),
            ("[build]\nprocessor = [\"zen3\"]", "2:1", "`processor` takes one text"),
            ("[targets.main]", "1:2", "heather.toml has `[package]` and `[build]`."),
            ("name = \"a\"", "1:1", "Put `[package]` above it."),
            // Keys of another version are its own business.
            ("[package]\nedition = \"3\"\nheather = \"99.0\"", "3:11", "this project is for Heather 99.0"),
        ] {
            let message = refused(source);
            assert!(message.starts_with(&format!("heather.toml:{line}: ")) && message.contains(said), "{source}\n{message}")
        }
    }
}
