//! The command line as data (docs/infrastructure/cli-design.md §4, §10).
//!
//! Every command `heather` accepts, every flag each one takes and every
//! environment variable the binary reads is declared once, in [`spec`]. This
//! module reads those tables to do what used to be restated by hand in each
//! command's parser and again in the daemon's client:
//!
//! - **the front door** ([`front_door`]): before anything runs, a command line
//!   is checked against its command's declaration. An unknown option, a
//!   missing value or a missing argument is refused here with a coded
//!   diagnostic (`error[cli/unknown-flag]`) and a "did you mean", instead of
//!   the whole usage text;
//! - **help** ([`help`]): `heather help`, `heather <command> --help` and `-h`,
//!   and `heather help --json`, the whole interface as data for agents and
//!   tools;
//! - **one spelling**: what passes the front door is handed on *canonical*:
//!   an alias becomes its flag's name, `--flag=value` becomes `--flag value`
//!   and `-L<dir>` becomes `-L <dir>`, so the command parsers and the daemon's
//!   client see one spelling of each flag;
//! - **the daemon's questions** ([`forces_local`], [`takes_value`],
//!   [`spec::process_scoped_env`]): whether a run may be served by the
//!   resident daemon is read from each flag's and variable's [`Daemon`]
//!   field rather than from lists kept beside the parser.
//!
//! Each command's own parser still turns the canonical spelling into its
//! options (phase P0 of the design's §11 declares the surface; porting the
//! parsers onto [`Matches`] follows command by command). Because the front
//! door refuses every undeclared flag, a flag a parser learns without being
//! declared is unreachable, and the declaration stays the surface.
//!
//! Dependency-free by policy (`issues/dependency-policy.md`), like the rest
//! of the crate.

pub mod help;
pub mod json;
pub mod spec;

/// How a flag takes its value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arity {
    /// `--cache`: no value; `--cache=x` is refused.
    Switch,
    /// `--cache-dir <dir>`, `--cache-dir=<dir>`, and for a one-letter flag
    /// `-L <dir>` or `-L<dir>`. The value is the next word whatever it is,
    /// as every parser has always read it (`--timings -` names stderr).
    Value(Kind, &'static str),
    /// `--explain-optimizer` alone or `--explain-optimizer=all`: the value
    /// is only ever attached, so the next word is never taken.
    Optional(Kind, &'static str),
}

/// What a value is, for help and for `help --json`. The front door checks
/// only that a value is there; each command still reads it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Path,
    Dir,
    File,
    /// A positive integer.
    Count,
    /// A non-negative integer.
    Int,
    Bytes,
    /// A declaration, module, function or symbol name.
    Name,
    Text,
    /// A comma-separated list.
    List,
    /// A small language of its own (`--limits dev,cpu=600`).
    Spec,
}

impl Kind {
    pub fn as_str(self) -> &'static str {
        match self {
            Kind::Path => "path",
            Kind::Dir => "dir",
            Kind::File => "file",
            Kind::Count => "count",
            Kind::Int => "int",
            Kind::Bytes => "bytes",
            Kind::Name => "name",
            Kind::Text => "text",
            Kind::List => "list",
            Kind::Spec => "spec",
        }
    }
}

/// What a flag (or an environment variable) does to a run. The design's
/// principle 2 (§2) is stated over this: settings that may come from the
/// environment are `Presentation`, `Resources` and `Location`; a `Weakens` or
/// `Selects` setting belongs on the command line, where a transcript shows it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Effect {
    /// What to work on, or how to read it (`-L`, `--type`, `--symbol`).
    Input,
    /// Where a product goes (`-o`, `--timings`).
    Output,
    /// Does more than report: writes sources, runs a program (`--fix`, `--run`).
    Action,
    /// Prints more or differently; never changes a verdict.
    Presentation,
    /// Threads, memory, time.
    Resources,
    /// Where stores, sockets and libraries are.
    Location,
    /// Accepts a weaker verdict than an unflagged run: a cache, stale images,
    /// a selection of declarations.
    Weakens,
    /// Chooses the policy a verdict is reached under (`--deny-axioms`,
    /// `--meaning-check`, a lexer, an evaluator).
    Selects,
    /// A protocol between processes, not for people.
    Internal,
}

impl Effect {
    pub fn as_str(self) -> &'static str {
        match self {
            Effect::Input => "input",
            Effect::Output => "output",
            Effect::Action => "action",
            Effect::Presentation => "presentation",
            Effect::Resources => "resources",
            Effect::Location => "location",
            Effect::Weakens => "weakens",
            Effect::Selects => "selects",
            Effect::Internal => "internal",
        }
    }
}

/// Whether the resident daemon (`crates/cli/src/daemon.rs`) may serve a run
/// that sets this.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Daemon {
    /// Forwarded to the daemon, which honours it.
    Forward,
    /// The run is this process's own: a run that sets it is not sent to a
    /// daemon (resource rails, the build planner, `--fix`'s writes, a
    /// process-scoped environment variable).
    Local,
    /// Read by the client itself (`--daemon`, `--socket`).
    Client,
    /// Never reaches a daemon decision: the command is not served by one.
    None,
}

impl Daemon {
    pub fn as_str(self) -> &'static str {
        match self {
            Daemon::Forward => "forward",
            Daemon::Local => "local",
            Daemon::Client => "client",
            Daemon::None => "none",
        }
    }
}

/// The help section a flag is listed under.
#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub enum Group {
    Common,
    Cache,
    Build,
    Output,
    Native,
    Daemon,
    Advanced,
    /// Listed nowhere: a protocol between processes.
    Internal,
}

impl Group {
    pub fn title(self) -> &'static str {
        match self {
            Group::Common => "Options",
            Group::Cache => "Cache and trust",
            Group::Build => "Build scheduling",
            Group::Output => "Output",
            Group::Native => "Native code",
            Group::Daemon => "Daemon",
            Group::Advanced => "Advanced",
            Group::Internal => "Internal",
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Group::Common => "common",
            Group::Cache => "cache",
            Group::Build => "build",
            Group::Output => "output",
            Group::Native => "native",
            Group::Daemon => "daemon",
            Group::Advanced => "advanced",
            Group::Internal => "internal",
        }
    }
}

/// One flag of one or more commands.
#[derive(Debug)]
pub struct Flag {
    /// The canonical spelling: `--cache-dir`, or a one-letter `-L`.
    pub name: &'static str,
    /// Other spellings, accepted and handed on as `name`.
    pub aliases: &'static [&'static str],
    pub arity: Arity,
    /// May be given more than once to mean more (`-L`, `--entry`).
    pub repeat: bool,
    pub group: Group,
    pub effect: Effect,
    pub daemon: Daemon,
    pub help: &'static str,
}

/// Flags are `static`s: one is the same flag as another when it is that
/// declaration.
impl PartialEq for Flag {
    fn eq(&self, other: &Flag) -> bool {
        std::ptr::eq(self, other)
    }
}

impl Eq for Flag {}

impl Flag {
    pub fn hidden(&self) -> bool {
        self.group == Group::Internal
    }

    fn spelled(&self, word: &str) -> bool {
        self.name == word || self.aliases.contains(&word)
    }

    pub(crate) fn one_letter(&self) -> bool {
        self.name.len() == 2 && !self.name.starts_with("--")
    }
}

/// One positional argument of a command's usage line.
#[derive(Debug)]
pub struct Positional {
    /// As the usage line spells it: `<file.hthr>`, `<file-or-dir>...`.
    pub name: &'static str,
    pub help: &'static str,
}

/// Where a command is listed in the overview.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Section {
    Check,
    Native,
    Object,
    Export,
    Service,
}

impl Section {
    pub fn title(self) -> &'static str {
        match self {
            Section::Check => "Checking",
            Section::Native => "Native code",
            Section::Object => "Object code",
            Section::Export => "Export",
            Section::Service => "Services and development",
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Section::Check => "check",
            Section::Native => "native",
            Section::Object => "object",
            Section::Export => "export",
            Section::Service => "service",
        }
    }
}

/// One command (or a command's subcommand, `daemon status`).
#[derive(Debug)]
pub struct Command {
    pub name: &'static str,
    pub section: Section,
    /// One line, lower case, no full stop: `elaborate and kernel-check …`.
    pub about: &'static str,
    pub positionals: &'static [Positional],
    /// How many positional words the command needs and allows.
    pub min: usize,
    pub max: Option<usize>,
    /// Flags under which `min` does not apply (`check --build-worker` reads
    /// its modules from standard input).
    pub min_unless: &'static [&'static str],
    pub flags: &'static [&'static Flag],
    pub subcommands: &'static [&'static Command],
    /// Whether `--` ends the options, every later word a positional (`eval`,
    /// for a term that starts with `-`).
    pub double_dash: bool,
    pub examples: &'static [&'static str],
    /// Paragraphs for `--help`: exit codes, what a mode means.
    pub notes: &'static [&'static str],
}

impl Command {
    /// The flags this command takes, its own and then the global ones.
    pub fn all_flags(&self) -> impl Iterator<Item = &'static Flag> + '_ {
        self.flags.iter().copied().chain(spec::GLOBAL_FLAGS.iter().copied())
    }

    pub fn flag(&self, word: &str) -> Option<&'static Flag> {
        self.all_flags().find(|f| f.spelled(word))
    }

    fn subcommand(&self, word: &str) -> Option<&'static Command> {
        self.subcommands.iter().copied().find(|c| c.name == word)
    }

    /// A group (`native`): subcommands, and nothing of its own.
    pub fn is_group(&self) -> bool {
        !self.subcommands.is_empty() && self.flags.is_empty() && self.positionals.is_empty()
    }
}

/// A coded refusal of a command line (exit 2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CliError {
    /// `cli/unknown-flag`, … (docs/infrastructure/cli-design.md §6.2).
    pub code: &'static str,
    pub message: String,
    /// `= help:` lines: what to type instead.
    pub helps: Vec<String>,
    /// The command's usage line, where there is a command.
    pub usage: Option<String>,
    /// `= note:` lines.
    pub notes: Vec<String>,
}

impl CliError {
    pub(crate) fn new(code: &'static str, message: String) -> CliError {
        CliError { code, message, helps: Vec::new(), usage: None, notes: Vec::new() }
    }

    fn of(mut self, path: &[&Command]) -> CliError {
        let name = command_name(path);
        self.usage = Some(help::usage_line(path));
        self.notes.push(format!("`{name} --help` lists every option"));
        self
    }

    /// Plain text, rustc's shape: a coded heading, then `= …` lines. The
    /// binary colours it at its output boundary (`color::cli_error`).
    pub fn render(&self) -> String {
        let mut out = format!("error[{}]: {}\n", self.code, self.message);
        for h in &self.helps {
            out.push_str(&format!("  = help: {h}\n"));
        }
        if let Some(usage) = &self.usage {
            out.push_str(&format!("  = {usage}\n"));
        }
        for n in &self.notes {
            out.push_str(&format!("  = note: {n}\n"));
        }
        out
    }
}

/// `heather daemon status`, for messages.
pub fn command_name(path: &[&Command]) -> String {
    let mut name = String::from("heather");
    for c in path {
        name.push(' ');
        name.push_str(c.name);
    }
    name
}

/// One word of a parsed command line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Item {
    Flag { flag: &'static Flag, value: Option<String> },
    Positional(String),
    /// The `--` of a command that takes one.
    DoubleDash,
}

/// A command line read against its command's declaration.
#[derive(Debug)]
pub struct Matches {
    /// The command and any subcommand: `[daemon, status]`.
    pub path: Vec<&'static Command>,
    pub items: Vec<Item>,
}

impl Matches {
    pub fn command(&self) -> &'static Command {
        self.path.last().copied().expect("a parsed command line names a command")
    }

    pub fn positionals(&self) -> impl Iterator<Item = &str> {
        self.items.iter().filter_map(|i| match i {
            Item::Positional(p) => Some(p.as_str()),
            _ => None,
        })
    }

    pub fn has(&self, name: &str) -> bool {
        self.items.iter().any(|i| matches!(i, Item::Flag { flag, .. } if flag.name == name))
    }

    /// Every value given to `name`, in order.
    pub fn values<'a>(&'a self, name: &'a str) -> impl Iterator<Item = &'a str> + 'a {
        self.items.iter().filter_map(move |i| match i {
            Item::Flag { flag, value: Some(v) } if flag.name == name => Some(v.as_str()),
            _ => None,
        })
    }

    /// The last value given to `name`: a flag given twice means its last.
    pub fn value<'a>(&'a self, name: &'a str) -> Option<&'a str> {
        self.values(name).last()
    }

    /// The command line in its one spelling: the command's words, then each
    /// item in order, a flag by its canonical name with its value as the next
    /// word (an `Optional` value stays attached, `--explain-optimizer=all`).
    pub fn canonical(&self) -> Vec<String> {
        let mut out: Vec<String> = self.path.iter().map(|c| c.name.to_string()).collect();
        for item in &self.items {
            match item {
                Item::Flag { flag, value } => match (flag.arity, value) {
                    (Arity::Optional(..), Some(v)) => out.push(format!("{}={v}", flag.name)),
                    (_, Some(v)) => {
                        out.push(flag.name.to_string());
                        out.push(v.clone());
                    }
                    (_, None) => out.push(flag.name.to_string()),
                },
                Item::Positional(p) => out.push(p.clone()),
                Item::DoubleDash => out.push("--".to_string()),
            }
        }
        out
    }
}

/// What the front door decided.
#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    /// Run this command line (canonical, command first).
    Run(Vec<String>),
    /// Print this and exit with `code`, on stdout or stderr.
    Print { text: String, stdout: bool, code: u8 },
}

/// The first thing `main` does with its arguments.
pub fn front_door(args: &[String]) -> Result<Outcome, CliError> {
    // Global flags may come before the command (`heather --limits dev check
    // f.hthr` has always worked: `limits::take_flag` looks everywhere).
    let mut leading = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        // A one-letter global with its value attached (`-Zlexer=linked`,
        // `-Pinner`).
        if let Some(f) = spec::GLOBAL_FLAGS.iter().find(|f| f.one_letter() && a.len() > 2 && a.starts_with(f.name)) {
            leading.push(f.name.to_string());
            leading.push(a[2..].trim_start_matches('=').to_string());
            i += 1;
            continue;
        }
        match spec::GLOBAL_FLAGS.iter().find(|f| f.spelled(a.split('=').next().unwrap_or(a))) {
            Some(f) if f.name == "--help" => return Ok(print_stdout(help::overview())),
            Some(f) if matches!(f.arity, Arity::Value(..)) && !a.contains('=') => {
                let Some(v) = args.get(i + 1) else {
                    return Err(CliError::new("cli/missing-value", format!("`{a}` needs a value: {}", placeholder(f))));
                };
                leading.push(f.name.to_string());
                leading.push(v.clone());
                i += 2;
            }
            Some(_) => {
                leading.push(a.to_string());
                i += 1;
            }
            None => break,
        }
    }
    let rest = &args[i..];
    let Some((first, rest)) = rest.split_first() else {
        return Ok(Outcome::Print { text: help::overview(), stdout: false, code: 2 });
    };
    match first.as_str() {
        "help" => return help_command(rest).map(print_stdout),
        // `heather x <task> [args…]`: the words after the task are the
        // task's, read by nothing here.
        "x" => return x_command(rest),
        "--version" | "-V" | "version" => return Ok(print_stdout(format!("heather {}\n", env!("CARGO_PKG_VERSION")))),
        _ => {}
    }
    let mut path = match spec::command(first) {
        Some(command) => vec![command],
        // An old name (§11.3): the command it became, said once.
        None => match spec::renamed(first) {
            Some(path) => {
                note(format!("note: `heather {first}` is now `{}`; the old name keeps working", command_name(&path)));
                path
            }
            None => return Err(unknown_command(first)),
        },
    };
    // A subcommand is the first word after its command (`daemon status`,
    // `native x86`).
    let mut words = rest;
    if path.len() == 1
        && let Some((w, more)) = words.split_first()
        && let Some(sub) = path[0].subcommand(w)
    {
        path.push(sub);
        words = more;
    }
    if let Some(long) = asks_for_help(path.last().unwrap(), words) {
        return Ok(print_stdout(help::command(&path, long)));
    }
    // `heather cache` with no subcommand shows status.
    if path.len() == 1 && path[0].name == "cache" && words.is_empty() {
        return Ok(Outcome::Run(vec!["cache".to_string(), "status".to_string()]));
    }
    let group = *path.last().unwrap();
    if group.is_group() {
        let subs: Vec<&str> = group.subcommands.iter().map(|c| c.name).collect();
        let message = match words.first() {
            Some(w) if !w.starts_with('-') => format!("`{}` has no command `{w}`", command_name(&path)),
            _ => format!("`{}` needs a command", command_name(&path)),
        };
        let mut err = CliError::new("cli/unknown-command", message);
        err.usage = Some(format!("usage: {} <command> [options] [arguments]", command_name(&path)));
        if let Some(near) = words.first().and_then(|w| nearest(w, subs.iter().copied())) {
            err.helps.push(format!("did you mean `{} {near}`?", command_name(&path)));
        }
        err.notes.push(format!("its commands are {}; `{} --help` says what each does", subs.join(", "), command_name(&path)));
        return Err(err);
    }
    let matches = read(path, words)?;
    let ignore_toolchain = matches.items.iter().any(|i| matches!(i, Item::Flag { flag, .. } if flag.name == "--ignore-toolchain"))
        || leading.iter().any(|f| f == "--ignore-toolchain");
    let cwd = std::env::current_dir().unwrap_or_default();
    let project_exempt = matches.path.len() == 1
        && matches!(matches.path[0].name, "check" | "verify" | "build" | "run")
        && crate::project::find(&cwd).is_some();
    if !project_exempt {
        check_counts(&matches)?;
    } else if let Some(max) = matches.command().max {
        if matches.positionals().count() > max {
            check_counts(&matches)?;
        }
    }
    let mut canonical = matches.canonical();
    // The binary dispatches a renamed command on its old name.
    let dispatch = spec::dispatch_name(&matches.path);
    canonical.splice(..matches.path.len(), dispatch.iter().map(|w| w.to_string()));
    // The leading globals go after the command's words: every reader of them
    // looks anywhere on the line, and the daemon's client and the dispatch
    // read the command first.
    let at = dispatch.len();
    canonical.splice(at..at, leading);
    // Check toolchain version pins for project-aware commands (never for
    // `new`, `init`, `env`, `help`, or `version`).
    if !ignore_toolchain
        && matches.path.len() == 1
        && matches!(matches.path[0].name, "check" | "verify" | "build" | "run" | "goals" | "watch" | "fix" | "eval" | "obligations" | "axioms")
    {
        crate::project::check_active_pin(&cwd)?;
    }
    let canonical = expand_profiles(&matches.path, canonical)?;
    let (matches_path, canonical) = expand_verify(&matches.path, canonical);
    let (matches_path, canonical) = match expand_test(&matches_path, canonical, &cwd)? {
        Err(done) => return Ok(done),
        Ok(pair) => pair,
    };
    let canonical = expand_build(&matches_path, canonical)?;
    let canonical = expand_targets(&matches_path, canonical)?;
    Ok(Outcome::Run(expand_fix(&matches_path, canonical)))
}

/// `heather x`: the task list, or the line that runs one.
fn x_command(rest: &[String]) -> Result<Outcome, CliError> {
    let cwd = std::env::current_dir().unwrap_or_default();
    let ws = crate::config::discover(&cwd)?;
    match rest.first().map(String::as_str) {
        None | Some("-h" | "--help") => match &ws {
            Some(ws) => Ok(print_stdout(crate::x::listing(ws))),
            None => {
                let mut err = CliError::new("cli/unknown-task", "there is no workspace here, so no tasks".into());
                err.notes.push("`heather x` runs the tasks of the nearest `.heather/config.toml` (its `[x]` table)".into());
                Err(err)
            }
        },
        Some(name) => {
            crate::x::find(ws.as_ref(), name)?;
            Ok(Outcome::Run(std::iter::once("x".to_string()).chain(rest.iter().cloned()).collect()))
        }
    }
}

/// `no command `x``, with the nearest command, or the nearest old name's
/// new one.
fn unknown_command(first: &str) -> CliError {
    let mut err = CliError::new("cli/unknown-command", format!("no command `{first}`"));
    let leaves: Vec<String> = spec::all().iter().filter(|p| !p.last().unwrap().is_group()).map(|p| command_name(p)["heather ".len()..].to_string()).collect();
    let old = spec::RENAMED.iter().map(|(o, _)| *o);
    let candidates = spec::COMMANDS.iter().map(|c| c.name).chain(old).chain(leaves.iter().map(String::as_str));
    if let Some(near) = nearest(first, candidates) {
        let near = spec::renamed(near).map_or(near.to_string(), |p| command_name(&p)["heather ".len()..].to_string());
        err.helps.push(format!("did you mean `heather {near}`?"));
    }
    err.usage = Some(help::TOP_USAGE.into());
    err.notes.push("`heather help` lists every command".into());
    err
}

/// Lines the front door has to say on stderr once the command runs (what
/// `@failed` stood for); `main` prints them with [`take_notes`], after the
/// process has executed itself again, so they are said once.
static NOTES: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());

fn note(line: String) {
    if let Ok(mut n) = NOTES.lock() {
        n.push(line);
    }
}

pub fn take_notes() -> Vec<String> {
    NOTES.lock().map(|mut n| std::mem::take(&mut *n)).unwrap_or_default()
}

/// `-e <source>` and `-` (stdin) are the run's one module
/// (docs/infrastructure/cli-design.md §7.5): refused beside another target,
/// beside each other, or beside a flag that needs a file (`--fix` writes one,
/// `--only` replays one); `--import` gives their imports and is refused
/// without them.
fn source_alone(items: &[Item], source: bool) -> Result<(), CliError> {
    let stdin = items.iter().filter(|i| matches!(i, Item::Positional(p) if p == "-")).count();
    let flag = |name: &str| items.iter().any(|i| matches!(i, Item::Flag { flag, .. } if flag.name == name));
    let conflict = |message: String| {
        let mut err = CliError::new("cli/source-conflict", message);
        err.notes.push("`-e <source>` (or `-`, stdin) is checked as a module of its own, importing what `--import` names".into());
        Err(err)
    };
    if !source && stdin == 0 {
        return if flag("--import") { conflict("`--import` names what the source of `-e` or `-` imports, and neither is given".into()) } else { Ok(()) };
    }
    let shown = if source { "-e" } else { "-" };
    if source && stdin > 0 {
        return conflict("`-e` and `-` each give the source to check: pass one".into());
    }
    if stdin > 1 {
        return conflict("`-` reads stdin once: name it once".into());
    }
    let others: Vec<&str> = items.iter().filter_map(|i| match i {
        Item::Positional(p) if p != "-" => Some(p.as_str()),
        _ => None,
    }).collect();
    if !others.is_empty() {
        return conflict(format!("`{shown}` is checked on its own, beside no other target (here {})", others.iter().map(|o| format!("`{o}`")).collect::<Vec<_>>().join(", ")));
    }
    for (name, why) in [("--fix", "edits the files it checks"), ("--only", "replays the rest of a file a check has seen before")] {
        if flag(name) {
            return conflict(format!("`{name}` {why}, and the source of `{shown}` is no file"));
        }
    }
    Ok(())
}

/// `verify …` is `check --no-cache …`: always checks directly against this
/// build's kernel (axioms remain allowed unless `--deny-axioms` is passed).
fn expand_verify(path: &[&'static Command], mut canonical: Vec<String>) -> (Vec<&'static Command>, Vec<String>) {
    if path.len() == 1 && path[0].name == "verify" {
        canonical.splice(0..1, ["check".to_string(), "--no-cache".to_string()]);
        (vec![&spec::CHECK], canonical)
    } else {
        (path.to_vec(), canonical)
    }
}

/// `test …` is `check --expectations …`, defaulting to the project's
/// `tests/` directory when no target is named.
fn expand_test(
    path: &[&'static Command],
    mut canonical: Vec<String>,
    cwd: &std::path::Path,
) -> Result<Result<(Vec<&'static Command>, Vec<String>), Outcome>, CliError> {
    if path.len() != 1 || path[0].name != "test" {
        return Ok(Ok((path.to_vec(), canonical)));
    }
    let matches = read(path.to_vec(), &canonical[1..])?;
    let has_target = matches.positionals().next().is_some();
    if !has_target {
        let Some(proj) = crate::project::discover(cwd)? else {
            return Err(CliError::new("cli/missing-argument", "`heather test` needs [<target>...] outside a `heather.toml` project".into()).of(path));
        };
        let Some(tests_dir) = proj.tests.filter(|p| p.is_dir()) else {
            return Ok(Err(print_stdout(format!("test: project `{}` has no `tests/` directory\n", proj.name))));
        };
        canonical.push(tests_dir.display().to_string());
    }
    canonical.splice(0..1, ["check".to_string(), "--expectations".to_string()]);
    Ok(Ok((vec![&spec::CHECK], canonical)))
}

/// `fix …` is `check --fix …`: the line `main` dispatches.
fn expand_fix(path: &[&'static Command], mut canonical: Vec<String>) -> Vec<String> {
    if path.len() == 1 && path[0].name == "fix" {
        canonical.splice(0..1, ["check".to_string(), "--fix".to_string()]);
    }
    canonical
}

/// The search path a command will have: `-L`, or the project's + toolchain's,
/// or the workspace's, or the default.
fn search_of(items: &[Item], cwd: &std::path::Path) -> Vec<std::path::PathBuf> {
    let explicit: Vec<std::path::PathBuf> = items
        .iter()
        .filter_map(|i| match i {
            Item::Flag { flag, value: Some(v) } if flag.name == "-L" => Some(cwd.join(v)),
            _ => None,
        })
        .collect();
    if !explicit.is_empty() {
        return explicit;
    }
    let ws = crate::config::workspace(cwd);
    if let Some(proj) = crate::project::current(cwd) {
        return proj.search_roots(cwd, ws.as_ref());
    }
    crate::config::default_search(cwd, ws.as_ref())
}

/// `build` and `run` (docs/infrastructure/cli-design.md §3) as the
/// `native owned` line they stand for, which is the line that runs, and is
/// said on stderr. `<file.hthr>::<function>` or `<module>::<function>`
/// names the function; `--emit` and `-o` become `--asm` and `--elf`; `run`'s
/// words after `--` become `--arg`s.
fn expand_build(path: &[&'static Command], canonical: Vec<String>) -> Result<Vec<String>, CliError> {
    if path.len() != 1 || !matches!(path[0].name, "build" | "run") {
        return Ok(canonical);
    }
    let running = path[0].name == "run";
    let matches = read(path.to_vec(), &canonical[1..])?;
    let cwd = std::env::current_dir().unwrap_or_default();
    let search = search_of(&matches.items, &cwd);
    let project = crate::project::discover(&cwd)?;

    // Check whether `--` appeared before any positional (so `heather run -- 5`
    // passes `5` as an argument to the project's default target rather than
    // treating `5` as a target name).
    let mut saw_double_dash_first = false;
    for item in &matches.items {
        match item {
            Item::DoubleDash => {
                saw_double_dash_first = true;
                break;
            }
            Item::Positional(_) => break,
            _ => {}
        }
    }

    let mut positionals = matches.items.iter().filter_map(|i| match i {
        Item::Positional(p) => Some(p.clone()),
        _ => None,
    });
    let (target_word, run_args): (Option<String>, Vec<String>) = if saw_double_dash_first && running {
        (None, positionals.collect())
    } else {
        (positionals.next(), positionals.collect())
    };

    // Inside a `heather.toml` project:
    // - `heather build` (no target) builds all active `[targets.*]` (or checks `src/` if none).
    // - `heather build <name>` / `heather run [name]` resolves a named `[targets.<name>]`.
    if let Some(proj) = &project {
        if !running && target_word.is_none() {
            let mut line = vec!["project-build".to_string()];
            for item in &matches.items {
                if !matches!(item, Item::Positional(_) | Item::DoubleDash) {
                    let tmp = Matches { path: path.to_vec(), items: vec![item.clone()] };
                    line.extend(tmp.canonical().into_iter().skip(1));
                }
            }
            return Ok(line);
        }
        let resolved_target = match &target_word {
            None if running => {
                let Some(t) = proj.default_run_target(&search) else {
                    let mut err = CliError::new(
                        "cli/unknown-target",
                        format!("project `{}` has no active default ELF target to run", proj.name),
                    );
                    let active: Vec<&str> = proj.active_targets(&search).into_iter().map(|t| t.name.as_str()).collect();
                    if !active.is_empty() {
                        err.helps.push(format!("name one explicitly: {}", active.join(", ")));
                    } else {
                        err.helps.push("add a `[targets.main]` entry with `kind = \"elf\"` to `heather.toml`, or pass `file.hthr::fn`".into());
                    }
                    return Err(err);
                };
                Some(t)
            }
            Some(name) if !name.contains(".hthr::") && !name.contains("::") => {
                match proj.target(name) {
                    Some(t) => Some(t),
                    None => {
                        let mut err = CliError::new(
                            "cli/unknown-target",
                            format!("project `{}` has no target `{name}` in {}", proj.name, proj.file.display()),
                        );
                        let names: Vec<&str> = proj.targets.iter().map(|t| t.name.as_str()).collect();
                        if let Some(near) = nearest(name, names.iter().copied()) {
                            err.helps.push(format!("did you mean `{near}`?"));
                        } else if !names.is_empty() {
                            err.notes.push(format!("declared targets: {}", names.join(", ")));
                        }
                        return Err(err);
                    }
                }
            }
            _ => None,
        };
        if let Some(t) = resolved_target {
            let (file, function) = proj.resolve_entry(t, &search).map_err(|msg| {
                CliError::new("cli/unknown-target", msg)
            })?;
            let out_default = t.out.as_ref().map(|p| p.display().to_string()).unwrap_or_else(|| t.name.clone());
            let mut line = vec!["compile-owned".to_string(), file.display().to_string(), function];
            let has_emit = matches.items.iter().any(|i| matches!(i, Item::Flag { flag, .. } if flag.name == "--emit" || flag.name == "-o"));
            if !running && !has_emit {
                match t.kind {
                    crate::project::TargetKind::Elf => line.extend(["--elf".to_string(), out_default.clone()]),
                    crate::project::TargetKind::Asm => line.extend(["--asm".to_string(), format!("{out_default}.s")]),
                }
            }
            if running {
                line.push("--run".into());
            }
            if !t.certify && !matches.items.iter().any(|i| matches!(i, Item::Flag { flag, .. } if flag.name == "--no-certify")) {
                line.push("--no-certify".into());
            }
            if let Some(s) = &t.stack
                && !matches.items.iter().any(|i| matches!(i, Item::Flag { flag, .. } if flag.name == "--stack"))
            {
                line.extend(["--stack".to_string(), s.clone()]);
            }
            if let Some(a) = &t.arena
                && !matches.items.iter().any(|i| matches!(i, Item::Flag { flag, .. } if flag.name == "--arena"))
            {
                line.extend(["--arena".to_string(), a.clone()]);
            }
            let effective_args = if !run_args.is_empty() { &run_args } else { &t.args };
            for a in effective_args {
                line.extend(["--arg".to_string(), a.clone()]);
            }
            let mut rest = Vec::new();
            for item in &matches.items {
                match item {
                    Item::Flag { flag, value: Some(v) } if flag.name == "--emit" => {
                        for kind in v.split(',').map(str::trim).filter(|k| !k.is_empty()) {
                            let (name, at) = match kind.split_once('=') {
                                Some((n, p)) => (n, Some(p.to_string())),
                                None => (kind, None),
                            };
                            match (name, at) {
                                ("asm", at) => line.extend(["--asm".to_string(), at.unwrap_or_else(|| format!("{out_default}.s"))]),
                                ("elf", at) => line.extend(["--elf".to_string(), at.unwrap_or_else(|| out_default.clone())]),
                                ("report", None) => line.push("--report".into()),
                                _ => return Err(CliError::new("cli/bad-value", format!("`--emit` writes no `{name}`"))),
                            }
                        }
                    }
                    Item::Flag { flag, value: Some(v) } if flag.name == "-o" => {
                        match t.kind {
                            crate::project::TargetKind::Elf => line.extend(["--elf".to_string(), v.clone()]),
                            crate::project::TargetKind::Asm => line.extend(["--asm".to_string(), v.clone()]),
                        }
                    }
                    Item::Positional(_) | Item::DoubleDash => {}
                    other => rest.push(other.clone()),
                }
            }
            let tail = Matches { path: vec![&spec::COMPILE_OWNED], items: rest };
            let tail_args: Vec<String> = tail.canonical().into_iter().skip(1).collect();
            if !tail_args.iter().any(|a| a == "--cache" || a == "--cache-dir" || a == "--no-cache") {
                line.push("--cache".into());
            }
            line.extend(tail_args);
            let shown: Vec<String> = std::iter::once("heather native owned".to_string()).chain(line[1..].iter().map(|w| shell_word(w))).collect();
            note(format!("{}: {}", path[0].name, shown.join(" ")));
            return Ok(line);
        }
    }

    let target = target_word.unwrap_or_default();
    let (file, function) = owned_target(&target, &cwd, &search)?;
    let bad = |message: String| {
        let mut err = CliError::new("cli/bad-value", message);
        err.notes.push("`--emit` takes `elf`, `asm` and `report`, each optionally `=<path>`: `--emit asm,elf=bin/gcd`".into());
        Err(err)
    };
    let (mut asm, mut elf, mut report) = (None::<Option<String>>, None::<Option<String>>, false);
    let mut out = None;
    let mut rest = Vec::new();
    for item in &matches.items {
        match item {
            Item::Flag { flag, value: Some(v) } if flag.name == "--emit" => {
                for kind in v.split(',').map(str::trim).filter(|k| !k.is_empty()) {
                    let (name, at) = match kind.split_once('=') {
                        Some((n, p)) => (n, Some(p.to_string())),
                        None => (kind, None),
                    };
                    match (name, at) {
                        ("asm", at) => asm = Some(at),
                        ("elf", at) => elf = Some(at),
                        ("report", None) => report = true,
                        ("report", Some(_)) => return bad("`--emit report` writes the executable `elf` names: give the path there".into()),
                        (other, _) => return bad(format!("`--emit` writes no `{other}`")),
                    }
                }
            }
            Item::Flag { flag, value } if flag.name == "-o" => out = value.clone(),
            Item::Positional(_) | Item::DoubleDash => {}
            other => rest.push(other.clone()),
        }
    }
    // `build` writes the executable unless it is told what else to write.
    if !running && asm.is_none() && elf.is_none() {
        elf = Some(None);
    }
    if report && elf.is_none() {
        elf = Some(None);
    }
    let out = out.unwrap_or_else(|| function.rsplit("::").next().unwrap_or(&function).to_string());
    let mut line = vec!["compile-owned".to_string(), file, function];
    if let Some(at) = asm {
        line.extend(["--asm".to_string(), at.unwrap_or_else(|| format!("{out}.s"))]);
    }
    if let Some(at) = elf {
        line.extend(["--elf".to_string(), at.unwrap_or_else(|| out.clone())]);
    }
    if report {
        line.push("--report".into());
    }
    if running {
        line.push("--run".into());
    }
    let mut tail = Matches { path: vec![&spec::COMPILE_OWNED], items: rest };
    tail.items.extend(run_args.into_iter().map(|a| Item::Flag { flag: &spec::OWNED_ARG, value: Some(a) }));
    line.extend(tail.canonical().into_iter().skip(1));
    let shown: Vec<String> = std::iter::once("heather native owned".to_string()).chain(line[1..].iter().map(|w| shell_word(w))).collect();
    note(format!("{}: {}", path[0].name, shown.join(" ")));
    Ok(line)
}

/// A word as a shell reads it back: quoted when it has a space or a shell
/// character.
pub fn shell_word(w: &str) -> String {
    if !w.is_empty() && w.chars().all(|c| c.is_alphanumeric() || "-_./:=,@%+#".contains(c)) {
        w.to_string()
    } else {
        format!("'{}'", w.replace('\'', "'\\''"))
    }
}

/// `build`'s target: `<file.hthr>::<function>`, or `<module>::<function>`
/// with the module found as `import` finds it. The function may itself be a
/// path (`List::sum`).
fn owned_target(word: &str, cwd: &std::path::Path, search: &[std::path::PathBuf]) -> Result<(String, String), CliError> {
    let refuse = |message: String| {
        let mut err = CliError::new("cli/unknown-target", message);
        err.notes.push("`build` and `run` name a function after its file or module: `arith.hthr::gcd`, `arith::gcd`".into());
        Err(err)
    };
    if let Some(at) = word.find(".hthr::") {
        let (file, function) = (&word[..at + ".hthr".len()], &word[at + ".hthr::".len()..]);
        if function.is_empty() {
            return refuse(format!("`{word}` names no function after its file"));
        }
        if !cwd.join(file).is_file() {
            return refuse(format!("no file `{file}`"));
        }
        return Ok((file.to_string(), function.to_string()));
    }
    let Some((module, function)) = word.split_once("::") else {
        return refuse(format!("`{word}` names no function: write `<file.hthr>::<function>` or `<module>::<function>`"));
    };
    match crate::loader::find_module(module, search) {
        Ok(file) => {
            let shown = file.strip_prefix(cwd).map(|p| p.display().to_string()).unwrap_or_else(|_| file.display().to_string());
            Ok((shown, function.to_string()))
        }
        Err(_) => refuse(format!("no module `{module}` in the search path (a file is written `{module}.hthr::{function}`)")),
    }
}

/// Reads a `check` or `goals` line's targets (`crate::targets`): a module,
/// a declaration, `file.hthr:<line>`, `@failed`, `@changed` become the files
/// and `--only` names the commands take. When any did, the line that runs is
/// said on stderr: what was checked is never left to a resolution the
/// reader cannot see. `@failed` also names the declarations its refusals
/// were in.
///
/// `@failed` is files, not declarations: `--only` replays the prefix from
/// the module's previous image, and a module that failed stored none.
fn expand_targets(path: &[&'static Command], canonical: Vec<String>) -> Result<Vec<String>, CliError> {
    if path.len() != 1 || !matches!(path[0].name, "check" | "goals" | "fix" | "watch" | "obligations") {
        return Ok(canonical);
    }
    // `obligations` lists whole files: a declaration is a selection within
    // a check, which it does not make. `watch` re-checks what `check` would.
    let whole_files = path[0].name == "obligations";
    let at = spec::dispatch_name(path).len();
    let mut matches = read(path.to_vec(), &canonical[at..])?;
    let cwd = std::env::current_dir().unwrap_or_default();
    let flagged = |items: &[Item], names: &[&str]| {
        items.iter().any(|i| matches!(i, Item::Flag { flag, .. } if names.contains(&flag.name)))
    };
    if matches!(path[0].name, "check" | "goals" | "fix") {
        source_alone(&matches.items, flagged(&matches.items, &["-e"]))?;
    }
    if path[0].name == "check" && flagged(&matches.items, &["--dry-run", "--diff"]) && !flagged(&matches.items, &["--fix"]) {
        let mut err = CliError::new("cli/flag-conflict", "`--dry-run` and `--diff` say what `--fix` does, and this line has no `--fix`".into());
        err.helps.push("`heather fix --dry-run --diff <target>`".into());
        return Err(err);
    }
    // Inside a `heather.toml` project, `heather check` / `heather verify` with
    // no targets checks `src/`, and `[policy] deny-axioms = true` adds
    // `--deny-axioms` automatically.
    let mut expanded = false;
    let project = crate::project::current(&cwd);
    if path[0].name == "check"
        && let Some(proj) = &project
    {
        let has_target = matches.items.iter().any(|i| matches!(i, Item::Positional(_)));
        let exempt = flagged(&matches.items, &["-e", "--build-worker"]);
        if !has_target && !exempt {
            if !proj.src.is_dir() {
                return Err(CliError::new(
                    "cli/unknown-target",
                    format!("project `{}` source directory `{}` does not exist", proj.name, proj.src.display()),
                ));
            }
            matches.items.push(Item::Positional(proj.src.display().to_string()));
            expanded = true;
        }
        if proj.deny_axioms && !flagged(&matches.items, &["--deny-axioms"]) {
            matches.items.push(Item::Flag { flag: &spec::DENY_AXIOMS, value: None });
            expanded = true;
        }
    }
    let search = search_of(&matches.items, &cwd);
    let mut items = Vec::new();
    let mut decls: Vec<(String, String)> = Vec::new();
    let mut failed_note = None;
    let mut after_dash = false;
    for item in std::mem::take(&mut matches.items) {
        let word = match &item {
            Item::Positional(p) if !after_dash => p.clone(),
            Item::DoubleDash => {
                after_dash = true;
                items.push(item);
                continue;
            }
            _ => {
                items.push(item);
                continue;
            }
        };
        match crate::targets::resolve(&word, &cwd, &search)? {
            None => items.push(item),
            Some(crate::targets::Target::Paths(files)) => {
                expanded = true;
                if word == "@failed" {
                    failed_note = crate::runs::failed(&cwd).ok();
                }
                items.extend(files.into_iter().map(Item::Positional));
            }
            Some(crate::targets::Target::Decl { file, name }) if whole_files => {
                let mut err = CliError::new(
                    "cli/unknown-target",
                    format!("`heather {}` takes files and modules; `{word}` is a declaration, which `check`, `goals`, `fix` and `watch` select", path[0].name),
                );
                err.helps.push(format!("name its file: `{file}`"));
                let _ = name;
                return Err(err);
            }
            Some(crate::targets::Target::Decl { file, name }) => {
                expanded = true;
                decls.push((file, name));
            }
        }
    }
    if !decls.is_empty() {
        let file = decls[0].0.clone();
        if let Some((other, name)) = decls.iter().find(|(f, _)| *f != file) {
            return Err(CliError::new(
                "cli/unknown-target",
                format!(
                    "declaration targets select within one module: `{}` is in `{file}`, `{name}` in `{other}`; check them in two runs",
                    decls[0].1
                ),
            ));
        }
        let others: Vec<String> = items.iter().filter_map(|i| match i { Item::Positional(p) => Some(p.clone()), _ => None }).collect();
        if let Some(other) = others.iter().find(|p| **p != file) {
            return Err(CliError::new(
                "cli/unknown-target",
                format!("a declaration target checks one module; `{other}` is another target beside `{}`: check it in its own run", decls[0].1),
            ));
        }
        if !flagged(&items, &["--cache", "--accept-stale-images", "--cache-dir"]) {
            let mut err = CliError::new(
                "cli/target-needs-cache",
                format!("`{}` is checked over the rest of its module, replayed from the cache, and this line has none", decls[0].1),
            );
            err.helps.push("add `-P inner` (or `-P cached`, or `--cache`)".into());
            err.notes.push("docs/infrastructure/check-only-design.md: a declaration target is `--only`".into());
            return Err(err);
        }
        let names: Vec<String> = decls.iter().map(|(_, n)| n.clone()).collect();
        // Beside any `--only` the line already has.
        match items.iter_mut().find_map(|i| match i {
            Item::Flag { flag, value: Some(v) } if flag.name == "--only" => Some(v),
            _ => None,
        }) {
            Some(v) => {
                v.push(',');
                v.push_str(&names.join(","));
            }
            None => {
                let first = items.iter().position(|i| matches!(i, Item::Positional(_) | Item::DoubleDash)).unwrap_or(items.len());
                items.insert(first, Item::Flag { flag: &spec::ONLY, value: Some(names.join(",")) });
            }
        }
        // A module the store has never held is checked whole the first time
        // rather than refused (`semantic.rs`, `CheckedWhole`): a target is a
        // request to check, not a probe that needs a prefix.
        if !items.iter().any(|i| matches!(i, Item::Flag { flag, .. } if flag.name == "--only-fallback")) {
            let at = items.iter().position(|i| matches!(i, Item::Positional(_) | Item::DoubleDash)).unwrap_or(items.len());
            items.insert(at, Item::Flag { flag: &spec::ONLY_FALLBACK, value: None });
        }
        if others.is_empty() {
            let first = items.iter().position(|i| matches!(i, Item::DoubleDash)).unwrap_or(items.len());
            items.insert(first, Item::Positional(file));
        }
    }
    matches.items = items;
    let line = matches.canonical();
    if expanded {
        let mut note = match &failed_note {
            Some(f) => format!("@failed ({}): heather {}", f.id, line.join(" ")),
            None => format!("targets: heather {}", line.join(" ")),
        };
        if let Some(decls) = failed_note.as_ref().and_then(|f| f.decls.as_ref().map(|d| (d, f.targets.len()))) {
            let (decls, n) = decls;
            note.push_str(&format!("\n  refused: {}", decls.join(", ")));
            if n == 1 {
                note.push_str(&format!(
                    "; over an image from an earlier passing `--cache` check, `--cache --only {}` checks just those",
                    decls.join(",")
                ));
            }
        }
        if let Ok(mut notes) = NOTES.lock() {
            notes.push(note);
        }
    }
    Ok(line)
}

/// Replaces each `-P <name>` of a canonical line with the flags its profile
/// stands for (`crate::config::profile_flags`), where it stood, so a flag
/// written after it still wins (`-P agent --format human`), and reads the
/// result again: what reaches a command never says `-P`. A workspace file
/// that does not read refuses every command (`error[cli/bad-config]`), as
/// Cargo refuses a bad `.cargo/config.toml`.
fn expand_profiles(path: &[&'static Command], canonical: Vec<String>) -> Result<Vec<String>, CliError> {
    let cwd = std::env::current_dir().unwrap_or_default();
    let workspace = crate::config::discover(&cwd)?;
    crate::config::user()?;
    let at = spec::dispatch_name(path).len();
    let end = canonical[at..].iter().position(|w| w == "--").map_or(canonical.len(), |p| p + at);
    if !canonical[at..end].iter().any(|w| w == "-P") {
        return Ok(canonical);
    }
    let command = *path.last().expect("a command");
    let takes = |flag: &str| command.flag(flag).is_some();
    let mut words = Vec::new();
    let mut i = at;
    while i < canonical.len() {
        if i < end && canonical[i] == "-P" {
            let name = canonical.get(i + 1).map(String::as_str).unwrap_or("");
            words.extend(crate::config::profile_flags(name, workspace.as_ref(), &command_name(path)[8..], &takes)?);
            i += 2;
        } else {
            words.push(canonical[i].clone());
            i += 1;
        }
    }
    let matches = read(path.to_vec(), &words)?;
    check_counts(&matches)?;
    let mut out = matches.canonical();
    let dispatch = spec::dispatch_name(&matches.path);
    out.splice(..matches.path.len(), dispatch.iter().map(|w| w.to_string()));
    Ok(out)
}

fn print_stdout(text: String) -> Outcome {
    Outcome::Print { text, stdout: true, code: 0 }
}

/// `-h` (short) or `--help` (long) before any `--`.
fn asks_for_help(command: &Command, words: &[String]) -> Option<bool> {
    for w in words {
        match w.as_str() {
            "--" if command.double_dash => return None,
            "--help" => return Some(true),
            "-h" => return Some(false),
            _ => {}
        }
    }
    None
}

/// `heather help [command [subcommand]] [--json]`, `heather help env`.
fn help_command(args: &[String]) -> Result<String, CliError> {
    let json = args.iter().any(|a| a == "--json");
    let words: Vec<&str> = args.iter().map(String::as_str).filter(|a| *a != "--json").collect();
    if json {
        return match words.as_slice() {
            [] => Ok(help::spec_json()),
            [name, more @ ..] => match help_path(name, more)? {
                Some(path) => Ok(help::command_spec_json(&path)),
                None => Err(CliError::new(
                    "cli/unexpected-argument",
                    format!("`heather help --json` takes a command, and `{name}` is a help topic; `heather help --json` alone holds every topic"),
                )),
            },
        };
    }
    match words.as_slice() {
        [] => Ok(help::overview()),
        ["agents"] => Ok(help::agents()),
        ["env"] => Ok(help::env()),
        ["limits"] => Ok(help::limits()),
        ["profiles"] => Ok(help::profiles()),
        ["-Z" | "z"] => Ok(help::z()),
        ["--trace" | "trace"] => Ok(help::trace()),
        ["config"] => Ok(help::config()),
        [name, more @ ..] => match help_path(name, more)? {
            Some(path) => Ok(help::command(&path, true)),
            None => unreachable!("every topic is matched above"),
        },
    }
}

/// The command a help line names (`build`, `native owned`, an old name),
/// `None` for a help topic, refused when it names neither.
fn help_path(name: &str, more: &[&str]) -> Result<Option<Vec<&'static Command>>, CliError> {
    if (help::TOPICS.contains(&name) || matches!(name, "z" | "trace")) && more.is_empty() && spec::command(name).is_none() {
        return Ok(None);
    }
    if let Some(path) = spec::renamed(name) {
        return Ok(Some(path));
    }
    let Some(command) = spec::command(name) else {
        let mut err = CliError::new("cli/unknown-command", format!("no command or help topic `{name}`"));
        let candidates = spec::COMMANDS.iter().map(|c| c.name).chain(help::TOPICS.iter().copied());
        if let Some(near) = nearest(name, candidates) {
            err.helps.push(format!("did you mean `heather help {near}`?"));
        }
        err.notes.push(format!("help topics: {}", help::TOPICS.join(", ")));
        return Err(err);
    };
    let mut path = vec![command];
    for w in more {
        match path.last().unwrap().subcommand(w) {
            Some(sub) => path.push(sub),
            None => {
                return Err(CliError::new("cli/unknown-command", format!("`{}` has no subcommand `{w}`", command_name(&path))));
            }
        }
    }
    Ok(Some(path))
}

/// Reads `words` against the last command of `path`: which words are flags,
/// which flags take a value, and which spelling each is in. Argument counts
/// are [`check_counts`]'s, which the front door applies; a command's own
/// parser reading a line it was handed (the daemon's forwarded requests)
/// calls this alone.
pub fn read(path: Vec<&'static Command>, words: &[String]) -> Result<Matches, CliError> {
    let command = *path.last().expect("a command");
    let mut items = Vec::new();
    let mut it = words.iter().peekable();
    while let Some(word) = it.next() {
        let w = word.as_str();
        if w == "--" {
            if !command.double_dash {
                return Err(unknown_flag(&path, w));
            }
            items.push(Item::DoubleDash);
            for p in it.by_ref() {
                items.push(Item::Positional(p.clone()));
            }
            break;
        }
        // A lone `-` is a positional: stdin, where a command reads it.
        if !w.starts_with('-') || w == "-" {
            items.push(Item::Positional(word.clone()));
            continue;
        }
        // `--name=value`, `--name value`, `-L value`, `-Lvalue`.
        let (name, attached) = match w.split_once('=') {
            Some((n, v)) if w.starts_with("--") => (n, Some(v)),
            _ => (w, None),
        };
        let (flag, attached) = match command.flag(name) {
            Some(f) => (f, attached),
            None => match one_letter_attached(command, w) {
                Some((f, v)) => (f, Some(v)),
                None => return Err(unknown_flag(&path, name)),
            },
        };
        let value = match flag.arity {
            Arity::Switch => {
                if attached.is_some() {
                    let mut err = CliError::new("cli/unexpected-value", format!("`{}` takes no value", flag.name)).of(&path);
                    err.helps.push(format!("write `{}` alone", flag.name));
                    return Err(err);
                }
                None
            }
            Arity::Value(..) => match attached {
                Some("") => return Err(missing_value(&path, flag)),
                Some(v) => Some(v.to_string()),
                None => match it.next() {
                    Some(v) => Some(v.clone()),
                    None => return Err(missing_value(&path, flag)),
                },
            },
            Arity::Optional(..) => match attached {
                Some("") => return Err(missing_value(&path, flag)),
                v => v.map(str::to_string),
            },
        };
        items.push(Item::Flag { flag, value });
    }
    Ok(Matches { path, items })
}

/// Whether a read line has as many positional words as its command needs
/// and allows.
pub fn check_counts(matches: &Matches) -> Result<(), CliError> {
    let path = &matches.path;
    let items = &matches.items;
    let command = matches.command();
    let positionals = matches.positionals().count();
    let exempt = command.min_unless.iter().any(|f| items.iter().any(|i| matches!(i, Item::Flag { flag, .. } if flag.name == *f)));
    if positionals < command.min && !exempt {
        let missing: Vec<&str> = command.positionals.iter().map(|p| p.name).collect();
        let what = if missing.is_empty() { "an argument".to_string() } else { missing.join(" ") };
        return Err(CliError::new("cli/missing-argument", format!("`{}` needs {what}", command_name(&path))).of(&path));
    }
    if let Some(max) = command.max
        && positionals > max
    {
        let extra: Vec<&str> = items.iter().filter_map(|i| match i {
            Item::Positional(p) => Some(p.as_str()),
            _ => None,
        }).skip(max).collect();
        let mut err = CliError::new(
            "cli/unexpected-argument",
            match max {
                0 => format!("`{}` takes no arguments; `{}` is not one", command_name(&path), extra[0]),
                _ => format!("`{}` takes {} argument{}; `{}` is one too many", command_name(&path), max, if max == 1 { "" } else { "s" }, extra[0]),
            },
        ).of(&path);
        if !command.subcommands.is_empty() && path.len() == 1 {
            let subs: Vec<&str> = command.subcommands.iter().map(|c| c.name).collect();
            err.helps.push(format!("its subcommands are {}", subs.join(", ")));
        }
        return Err(err);
    }
    Ok(())
}

/// `-Lvalue`: a one-letter flag that takes a value, with the value attached.
fn one_letter_attached<'w>(command: &Command, word: &'w str) -> Option<(&'static Flag, &'w str)> {
    if word.starts_with("--") || word.len() <= 2 || !word.is_char_boundary(2) {
        return None;
    }
    let (head, value) = word.split_at(2);
    command.all_flags().find(|f| f.one_letter() && f.name == head && matches!(f.arity, Arity::Value(..))).map(|f| (f, value))
}

fn placeholder(flag: &Flag) -> &'static str {
    match flag.arity {
        Arity::Value(_, p) | Arity::Optional(_, p) => p,
        Arity::Switch => "",
    }
}

fn missing_value(path: &[&Command], flag: &Flag) -> CliError {
    let mut err = CliError::new("cli/missing-value", format!("`{}` needs a value: {}", flag.name, placeholder(flag))).of(path);
    err.helps.push(match flag.arity {
        Arity::Optional(_, p) => format!("write `{}` alone, or `{}={p}`", flag.name, flag.name),
        _ => format!("write `{} {}`", flag.name, placeholder(flag)),
    });
    err
}

fn unknown_flag(path: &[&Command], word: &str) -> CliError {
    let command = *path.last().unwrap();
    let name = command_name(path);
    let mut err = CliError::new("cli/unknown-flag", format!("unknown option `{word}` for `{name}`")).of(path);
    let visible = command.all_flags().filter(|f| !f.hidden());
    if let Some(near) = nearest(word, visible.flat_map(|f| std::iter::once(f.name).chain(f.aliases.iter().copied()))) {
        let canonical = command.flag(near).map_or(near, |f| f.name);
        err.helps.push(format!("did you mean `{canonical}`?"));
    } else {
        // Another command's option: say whose.
        let owners: Vec<String> = spec::all().iter()
            .filter(|p| p.last().unwrap().flags.iter().any(|f| f.spelled(word) && !f.hidden()))
            .map(|p| command_name(p))
            .collect();
        if !owners.is_empty() {
            let list: Vec<String> = owners.iter().map(|o| format!("`{o}`")).collect();
            err.helps.push(format!("`{word}` is an option of {}", list.join(", ")));
        }
    }
    if word == "--" {
        err.helps.clear();
        err.helps.push(format!("`{name}` reads no `--`: every word that does not start with `-` is an argument"));
    }
    err
}

/// The candidate closest to `word`, if it is close: Damerau–Levenshtein
/// (adjacent transpositions count one), within a third of the word's length
/// and at least one edit, as Cargo suggests.
pub fn nearest<'a>(word: &str, candidates: impl Iterator<Item = &'a str>) -> Option<&'a str> {
    let limit = (word.chars().count() / 3).max(1);
    let mut best: Option<(usize, &str)> = None;
    for c in candidates {
        let d = distance(word, c);
        if d <= limit && best.is_none_or(|(b, _)| d < b) {
            best = Some((d, c));
        }
    }
    best.map(|(_, c)| c)
}

/// Optimal string alignment distance.
pub fn distance(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    let (n, m) = (a.len(), b.len());
    let mut d = vec![vec![0usize; m + 1]; n + 1];
    for (i, row) in d.iter_mut().enumerate() {
        row[0] = i;
    }
    for j in 0..=m {
        d[0][j] = j;
    }
    for i in 1..=n {
        for j in 1..=m {
            let cost = usize::from(a[i - 1] != b[j - 1]);
            d[i][j] = (d[i - 1][j] + 1).min(d[i][j - 1] + 1).min(d[i - 1][j - 1] + cost);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                d[i][j] = d[i][j].min(d[i - 2][j - 2] + 1);
            }
        }
    }
    d[n][m]
}

/// Whether `word`, a flag of `command`, means the run must stay in this
/// process rather than go to the daemon ([`Daemon::Local`]). Reads canonical
/// spelling and `--flag=value` alike.
pub fn forces_local(command: &str, word: &str) -> bool {
    flag_of(command, word).is_some_and(|f| f.daemon == Daemon::Local)
}

/// Whether `word`, a flag of `command`, takes the next word as its value.
pub fn takes_value(command: &str, word: &str) -> bool {
    !word.contains('=') && flag_of(command, word).is_some_and(|f| matches!(f.arity, Arity::Value(..)))
}

fn flag_of(command: &str, word: &str) -> Option<&'static Flag> {
    let name = if word.starts_with("--") { word.split('=').next().unwrap_or(word) } else { word };
    spec::by_dispatch_name(command)?.flag(name)
}

#[cfg(test)]
mod tests;
