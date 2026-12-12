//! Help, written from the declarations in [`spec`](super::spec): the
//! overview, a command's `-h` and `--help`, the topics, and
//! `heather help --json` (docs/infrastructure/cli-design.md §4.4).
//!
//! Everything here is plain text. Help is the product of the command that
//! asked for it, so it goes to stdout.

use super::{json, spec, Arity, Command, Flag, Group, Section};

/// `heather help <topic>`.
/// The usage line of `heather` itself, before a command is known.
pub const TOP_USAGE: &str = "usage: heather <command> [options] [arguments]";

pub const TOPICS: &[&str] = &["agents", "env", "limits", "profiles", "-Z", "--trace", "config"];

/// The codes of the refusals the front door gives, for `help --json`.
pub const CODES: &[(&str, &str)] = &[
    ("cli/unknown-command", "no command (or help topic) by that name"),
    ("cli/unknown-flag", "the command takes no option by that name"),
    ("cli/missing-value", "an option that takes a value was given none"),
    ("cli/unexpected-value", "an option that takes no value was given one (`--cache=x`)"),
    ("cli/missing-argument", "the command needs more arguments"),
    ("cli/unexpected-argument", "the command takes fewer arguments"),
    ("cli/unknown-code", "`heather explain` was given a code no page answers"),
    ("cli/unknown-profile", "`-P` names no profile, or one whose flags the command does not take"),
    ("cli/unknown-switch", "`-Z` or `--trace` names no switch or trace, or gives it a value it does not take"),
    ("cli/bad-config", "the workspace's `.heather/config.toml` (or `~/.heather/config.toml`) does not read"),
    ("cli/unknown-run", "`heather show` names no recorded run, or nothing in one"),
    ("cli/nothing-failed", "`@failed` found no recorded `check` that refused something"),
    ("cli/unknown-target", "a target names no file, directory, module or declaration"),
    ("cli/target-needs-cache", "a declaration target was given on a line without the cache it replays from"),
    ("cli/unknown-task", "`heather x` names no task of the workspace's `[x]` table"),
    ("cli/flag-conflict", "an option was given without the option it qualifies (`--diff` without `--fix`)"),
    ("cli/bad-value", "an option was given a value it does not take (`--emit pdf`)"),
    ("cli/source-conflict", "`-e` or `-` (stdin) was given beside another target or a flag that needs a file, or `--import` without either"),
];

const WIDTH: usize = 100;

/// `usage: heather check [options] <target>...`
pub fn usage_line(path: &[&Command]) -> String {
    let command = *path.last().expect("a command");
    let mut line = format!("usage: {}", super::command_name(path));
    if !command.subcommands.is_empty() {
        let subs: Vec<&str> = command.subcommands.iter().map(|c| c.name).collect();
        line.push_str(&format!(" [{}]", subs.join(" | ")));
    }
    if command.flags.iter().any(|f| !f.hidden()) {
        line.push_str(" [options]");
    }
    for p in command.positionals {
        line.push(' ');
        line.push_str(p.name);
    }
    line
}

/// How a flag is spelled in a help listing: `-L <dir>`, `-v, --verbose`,
/// `--explain-optimizer[=all]`.
fn spelling(flag: &Flag) -> String {
    let short: Vec<&str> = flag.aliases.iter().copied().filter(|a| a.len() == 2 && !a.starts_with("--")).collect();
    let mut s = String::new();
    for a in &short {
        s.push_str(a);
        s.push_str(", ");
    }
    s.push_str(flag.name);
    match flag.arity {
        Arity::Switch => {}
        Arity::Value(_, p) => {
            s.push(' ');
            s.push_str(p);
        }
        Arity::Optional(_, p) => s.push_str(&format!("[={p}]")),
    }
    s
}

fn long_aliases(flag: &Flag) -> Vec<&'static str> {
    flag.aliases.iter().copied().filter(|a| a.starts_with("--")).collect()
}

/// `text` wrapped to the width, each line after the first indented by
/// `indent`.
fn wrap(text: &str, first: usize, indent: usize) -> String {
    let mut out = String::new();
    let mut col = first;
    let mut line_start = true;
    for word in text.split_whitespace() {
        let w = word.chars().count();
        if !line_start && col + 1 + w > WIDTH {
            out.push('\n');
            out.push_str(&" ".repeat(indent));
            col = indent;
            line_start = true;
        }
        if !line_start {
            out.push(' ');
            col += 1;
        }
        out.push_str(word);
        col += w;
        line_start = false;
    }
    out
}

/// One aligned `  name  help` row.
fn row(out: &mut String, name: &str, help: &str, column: usize) {
    let lead = format!("  {name}");
    let n = lead.chars().count();
    if n + 2 <= column {
        out.push_str(&lead);
        out.push_str(&" ".repeat(column - n));
        out.push_str(&wrap(help, column, column));
    } else {
        out.push_str(&lead);
        out.push('\n');
        out.push_str(&" ".repeat(column));
        out.push_str(&wrap(help, column, column));
    }
    out.push('\n');
}

fn flag_help(flag: &Flag) -> String {
    let aliases = long_aliases(flag);
    let mut help = flag.help.to_string();
    if flag.repeat {
        help.push_str(" [repeatable]");
    }
    if !aliases.is_empty() {
        let list: Vec<String> = aliases.iter().map(|a| format!("`{a}`")).collect();
        help.push_str(&format!(" [also {}]", list.join(", ")));
    }
    help
}

/// A command's help: `long` for `--help`, the summary for `-h`.
pub fn command(path: &[&Command], long: bool) -> String {
    let command = *path.last().expect("a command");
    let name = super::command_name(path);
    let mut out = format!("{name}: {}\n\n{}\n", command.about, usage_line(path));
    let visible: Vec<&Flag> = command.flags.iter().copied().filter(|f| !f.hidden()).collect();
    let column = visible
        .iter()
        .map(|f| spelling(f).chars().count() + 4)
        .chain(command.positionals.iter().map(|p| p.name.chars().count() + 4))
        .max()
        .unwrap_or(0)
        .clamp(12, 30);
    if !command.subcommands.is_empty() {
        out.push_str("\nSubcommands:\n");
        for sub in command.subcommands {
            row(&mut out, sub.name, sub.about, column);
        }
    }
    if long && !command.positionals.is_empty() {
        out.push_str("\nArguments:\n");
        for p in command.positionals {
            row(&mut out, p.name, p.help, column);
        }
    }
    let mut groups: Vec<Group> = visible.iter().map(|f| f.group).collect();
    groups.sort();
    groups.dedup();
    for group in groups {
        if !long && group != Group::Common {
            continue;
        }
        out.push_str(&format!("\n{}:\n", group.title()));
        for f in visible.iter().filter(|f| f.group == group) {
            row(&mut out, &spelling(f), &flag_help(f), column);
        }
    }
    if long {
        if !command.examples.is_empty() {
            out.push_str("\nExamples:\n");
            for e in command.examples {
                out.push_str(&format!("  {e}\n"));
            }
        }
        for note in command.notes {
            out.push('\n');
            out.push_str(&wrap(note, 0, 0));
            out.push('\n');
        }
        out.push_str(&format!(
            "\nEvery command also takes {} (`heather help limits`) and -h/--help.\n",
            spelling(&spec::LIMITS)
        ));
    } else {
        let hidden_groups = visible.iter().filter(|f| f.group != Group::Common).count();
        out.push_str(&match hidden_groups {
            0 => format!("\n`{name} --help` adds the arguments and examples.\n"),
            n => format!("\n`{name} --help` lists {n} more option{}, the arguments and examples.\n", if n == 1 { "" } else { "s" }),
        });
    }
    out
}

/// `heather`, `heather help`, `heather --help`.
pub fn overview() -> String {
    let mut out = format!("heather: the Heather proof checker and compiler\n\n{TOP_USAGE}\n");
    let column = 20;
    for section in [Section::Check, Section::Native, Section::Object, Section::Export, Section::Service] {
        out.push_str(&format!("\n{}:\n", section.title()));
        for c in spec::COMMANDS.iter().filter(|c| c.section == section) {
            if c.is_group() {
                for sub in c.subcommands {
                    row(&mut out, &format!("{} {}", c.name, sub.name), sub.about, column);
                }
            } else {
                row(&mut out, c.name, c.about, column);
            }
        }
    }
    out.push_str("\nGlobal options:\n");
    row(&mut out, &spelling(&spec::LIMITS), "resource limits for this process, e.g. `dev` (`heather help limits`)", column);
    row(&mut out, &spelling(&spec::PROFILE), "a named bundle of flags: `cached`, `inner`, or the workspace's (`heather help profiles`)", column);
    row(&mut out, &spelling(&spec::Z), "a switch that selects what a run means (`heather help -Z`)", column);
    row(&mut out, &spelling(&spec::TRACE), "print what a part of the run does, on stderr (`heather help --trace`)", column);
    row(&mut out, &spelling(&spec::HELP), spec::HELP.help, column);
    row(&mut out, "-V, --version", "print the version", column);
    out.push_str(
        "\n`heather help <command>` or `heather <command> --help` for a command's options.\n\
         `heather help --json` prints this whole interface as data (`heather help --json <command>`, one command).\n\
         Topics: `heather help agents` (driving heather from a script or an agent), `heather help env`\n\
         (environment variables), `heather help limits` (resource rails), `heather help profiles`,\n\
         `heather help -Z`, `heather help --trace`, `heather help config` (`.heather/config.toml`).\n\
         `heather env` shows the settings a run here would take.\n",
    );
    out
}

/// `heather help env`.
pub fn env() -> String {
    let mut out = String::from("Environment variables heather reads\n\n");
    out.push_str(&wrap(
        "The kind says what a variable can change: `presentation`, `resources` and `location` never \
         change a verdict; `selects` and `weakens` can, and belong on the command line where a \
         transcript shows them (docs/infrastructure/cli-design.md §2, §5.2). A `check`, `eval` or \
         native run with a `local` variable set runs in this process, not in a resident daemon.",
        0,
        0,
    ));
    out.push_str("\n\n");
    let column = 31;
    for v in spec::ENV {
        let local = if v.daemon == super::Daemon::Local { ", local" } else { "" };
        row(&mut out, v.name, &format!("[{}{local}] {}", v.effect.as_str(), v.help), column);
    }
    out
}

/// `heather help limits`.
pub fn limits() -> String {
    let text = "Resource limits (`--limits <spec>`, or HEATHER_LIMITS)\n\n\
        Development runs of heather can take a machine's whole memory or run for hours; `--limits` \
        caps this process with setrlimit, soft and hard, as `ulimit` would. Off unless asked for, \
        or unless the workspace's `.heather/config.toml` sets `[defaults] limits`. The flag wins \
        over the variable, which wins over the workspace (`HEATHER_LIMITS=off`: none). `daemon` \
        and `watch` take only the workspace's core limit: a CPU limit would count their whole life, \
        and the daemon keeps its own memory in bounds (HEATHER_DAEMON_SOFT_RSS_MB).\n\n\
        A spec is read left to right:\n\
        \x20 dev            memory=8G,cpu=120,core=0 (the repository's rail)\n\
        \x20 off            no limits\n\
        \x20 memory=<size>  address space, e.g. 8G, 512M\n\
        \x20 cpu=<seconds>  CPU time\n\
        \x20 core=<size>    core file size; 0 keeps a killed run from writing one\n\n\
        Examples: `--limits dev`, `--limits dev,cpu=600`, `--limits memory=16G`.\n\n\
        A limit is only ever lowered: under a 6 GiB rail, `dev` stays at 6 GiB.\n";
    text.to_string()
}

/// `heather help profiles`.
pub fn profiles() -> String {
    let mut out = String::from("Profiles (`-P <name>`, repeatable)\n\n");
    out.push_str(&wrap(
        "A profile is shorthand for flags, written where `-P` stands, so a flag after it still wins \
         (`-P agent --format human`). The default is `exact`, and configuration cannot change it: an \
         unflagged `heather check` is the merge gate in every checkout. The built-in profiles are the \
         only ones that may weaken a verdict; a workspace's own (`[profile.<name>]` in \
         `.heather/config.toml`) set presentation and resources only (`format`, `kernel-workers`, \
         `limits`), and apply where the command takes them.",
        0,
        0,
    ));
    out.push_str("\n\n");
    for (name, flags, about) in crate::config::BUILTIN_PROFILES {
        let flags = if flags.is_empty() { "(no flags)".to_string() } else { flags.join(" ") };
        row(&mut out, name, &format!("{about}; {flags}"), 10);
    }
    if let Ok(Some(ws)) = crate::config::discover(&std::env::current_dir().unwrap_or_default()) {
        for p in &ws.profiles {
            let mut flags = Vec::new();
            if let Some(f) = &p.settings.format {
                flags.push(format!("--format {f}"));
            }
            if let Some(n) = p.settings.kernel_workers {
                flags.push(format!("--kernel-workers {n}"));
            }
            if let Some(l) = &p.settings.limits {
                flags.push(format!("--limits {l}"));
            }
            let about = p.about.as_deref().unwrap_or("this workspace's");
            row(&mut out, &p.name, &format!("{about}; {}", flags.join(" ")), 10);
        }
    }
    out
}

/// `heather help agents`: how to drive heather from a script or an agent
/// (docs/infrastructure/cli-design.md §9): the loop, then the parts it is
/// made of. The profiles and tasks are this workspace's, read as `profiles`
/// reads them; the rest is fixed text, kept short enough to read whole.
pub fn agents() -> String {
    let ws = crate::config::discover(&std::env::current_dir().unwrap_or_default()).ok().flatten();
    let mut out = String::from("Driving heather from a script or an agent\n\n");
    let section = |out: &mut String, title: &str, rows: &[(&str, &str)]| {
        out.push_str(title);
        out.push('\n');
        let column = rows.iter().map(|(n, _)| n.chars().count() + 4).max().unwrap_or(0).min(36);
        for (name, help) in rows {
            row(out, name, help, column);
        }
        out.push('\n');
    };
    let agent = ws.as_ref().is_some_and(|w| w.profiles.iter().any(|p| p.name == "agent"));
    let check = if agent { "heather check -P agent <target>" } else { "heather check --format short <target>" };
    section(&mut out, "The loop", &[
        (check, "one line per diagnostic, each ending in its id: `(d3)`"),
        ("heather show run:last#d3", "that diagnostic whole, from the run's record: no re-run"),
        ("heather goals <target>", "the open goals, each with the hypotheses in scope"),
        ("heather explain <code>", "what a code (`conv/mismatch`) means and what usually fixes it"),
        ("heather check @failed", "check again what the last check refused"),
        ("heather fix --dry-run --diff <target>", "what the machine-applicable fixes would change; drop `--dry-run` to write them"),
        ("heather check --plan <target>", "what would replay or elaborate and what the last such check cost; runs nothing"),
    ]);
    section(&mut out, "Targets (`check`, `goals`, `fix`, `watch`)", &[
        ("<file.hthr>, <dir>", "a file with its imports; a directory's files as one closure"),
        ("<module>", "a module by name, as `import` finds it (`list`)"),
        ("<module>::<decl>", "one declaration over its module's replayed prefix; needs the cache (`-P inner`); a failed verdict says whether the declaration itself checked"),
        ("<file.hthr>:<line>", "the declaration around that line, the same way"),
        ("@failed, @changed", "what the last check refused; the `.hthr` files git sees changed"),
        ("-e '<source>' [--import m]", "check text as a module of its own, shown as `<-e>`"),
        ("-", "the same, read from stdin, shown as `<stdin>`"),
    ]);
    section(&mut out, "Output", &[
        ("--format short", "`path:line:col: severity[code]: message (dN)`, then one verdict line per target"),
        ("--format json (--json)", "a stream of JSON events: `diagnostic` (code, position, summary, module, decl, goals), `verdict`, `end`; docs/infrastructure/check-events.schema.json"),
        ("--max-output <size>", "print at most this much, errors first; the record keeps the rest (an `elided` event says so)"),
        ("heather show run:last", "the last run again, in any `--format`; `#goals`, `#timings`, `#dN`, `#cache`"),
        ("--all-warnings", "print imported modules' warnings too (only the targets' are printed; the verdict counts the rest)"),
        ("heather show runs", "the recorded runs, newest last"),
    ]);
    out.push_str(&wrap(
        "Verdicts: an unflagged `check` is the merge gate, every declaration facing this build's kernel. \
         A run that trusted anything says so on its verdict line: a cache, stale images, `--only`, and each \
         `-Z` switch in effect. Read the verdict line, not the exit code alone, before calling work verified.",
        0,
        0,
    ));
    out.push_str("\n\n");
    section(&mut out, "Exit codes", &[
        ("0", "every target checked"),
        ("1", "diagnostics: the targets do not check"),
        ("2", "the run could not start: usage (`cli/...`), a file or import (`load/...`)"),
        ("3", "a rail stopped it: `rail/cpu`, `rail/memory`, naming the declaration that was running"),
        ("4", "heather panicked (`internal/panic`): a bug in heather, not in the source"),
        ("130", "interrupted"),
    ]);
    out.push_str(&wrap(
        "Rails: deep checks can take much memory. Cap a run with `--limits dev` (8 GiB, 120 CPU-s, no core \
         file) and loosen one bound at a time (`--limits dev,cpu=600`); `heather help limits`. A run stopped \
         at a rail exits 3 and its record says where it was.",
        0,
        0,
    ));
    out.push_str("\n\n");
    let mut profiles: Vec<(String, String)> = crate::config::BUILTIN_PROFILES
        .iter()
        .map(|(name, flags, _)| (name.to_string(), if flags.is_empty() { "(no flags)".to_string() } else { flags.join(" ") }))
        .collect();
    for p in ws.iter().flat_map(|w| &w.profiles) {
        let s = &p.settings;
        let flags: Vec<String> = [
            s.format.as_ref().map(|f| format!("--format {f}")),
            s.max_output.as_ref().map(|m| format!("--max-output {m}")),
            s.kernel_workers.map(|n| format!("--kernel-workers {n}")),
            s.limits.as_ref().map(|l| format!("--limits {l}")),
        ]
        .into_iter()
        .flatten()
        .collect();
        profiles.push((p.name.clone(), flags.join(" ")));
    }
    let rows: Vec<(String, String)> = profiles.into_iter().map(|(n, f)| (format!("-P {n}"), f)).collect();
    section(&mut out, "Profiles here (`heather help profiles`)", &rows.iter().map(|(a, b)| (a.as_str(), b.as_str())).collect::<Vec<_>>());
    if let Some(w) = ws.as_ref().filter(|w| !w.tasks.is_empty()) {
        let rows: Vec<(String, String)> = w
            .tasks
            .iter()
            .map(|t| (format!("heather x {}", t.name), format!("{} ({})", t.about.clone().unwrap_or_default(), t.run).trim_start().to_string()))
            .collect();
        section(&mut out, "This workspace's tasks (`heather x`; `.heather/config.toml` `[x]`)", &rows.iter().map(|(a, b)| (a.as_str(), b.as_str())).collect::<Vec<_>>());
    }
    out.push_str(&wrap(
        "The whole interface as data: `heather help --json` (every command, flag, code and variable; \
         `heather help --json check` for one command), \
         `heather env --json` (every setting in effect and where it came from), `heather <command> --help`.",
        0,
        0,
    ));
    out.push('\n');
    out
}

/// `heather help -Z`.
pub fn z() -> String {
    let mut out = String::from("Switches (`-Z <name>=<value>`, repeatable; unstable)\n\n");
    out.push_str(&wrap(
        "A `-Z` switch selects what a run means: which evaluator reads values, which lexer cuts \
         tokens. Each one in effect is named beside the run's verdicts (`note: this run was under \
         -Z lexer=linked`, and `z` in each JSON verdict), with its source when its old variable set \
         it. A run under one is never served by a resident daemon. The old variables stay as aliases.",
        0,
        0,
    ));
    out.push_str("\n\n");
    for s in spec::Z_SWITCHES {
        row(&mut out, &format!("{}={}", s.name, s.values.join("|")), &format!("{} (was {})", s.help, s.var), 34);
    }
    out
}

/// `heather help --trace`.
pub fn trace() -> String {
    let mut out = String::from("Traces (`--trace <name[=value],...>`, or HEATHER_TRACE)\n\n");
    out.push_str(&wrap(
        "A trace prints what a part of the run does, on stderr, and never changes a verdict, so it \
         may come from the environment too. Each is a name for an older variable, which still works.",
        0,
        0,
    ));
    out.push_str("\n\n");
    for t in spec::TRACES {
        let name = match t.value {
            spec::TraceValue::None => t.name.to_string(),
            spec::TraceValue::Optional(v) => format!("{}[={v}]", t.name),
            spec::TraceValue::Required(v) => format!("{}={v}", t.name),
        };
        row(&mut out, &name, &format!("{} (was {})", t.help, t.var), 40);
    }
    out
}

/// `heather help config`.
pub fn config() -> String {
    let mut out = String::from("Workspace configuration (`.heather/config.toml`)\n\n");
    out.push_str(&wrap(
        "heather reads the nearest `.heather/config.toml` above the working directory; that \
         directory is the workspace. Outside one, heather behaves as it always has. `heather env` \
         shows what a run here takes and from where. The file is not a package manifest:",
        0,
        0,
    ));
    out.push_str(
        "\n\n\
         \x20 [paths]\n\
         \x20 search = [\"lib/std\", \"lib\"]      # the default search path, joined to the workspace root\n\n\
         \x20 [defaults]\n\
         \x20 limits = \"dev\"                   # the default `--limits` (HEATHER_LIMITS and the flag win)\n\
         \x20 kernel-workers = 8               # the default `--kernel-workers`\n\
         \x20 format = \"human\"                 # the default `check --format`\n\
         \x20 max-output = \"64KiB\"             # the default `check --max-output`\n\n\
         \x20 [profile.agent]                  # `-P agent`: presentation and resources only\n\
         \x20 format = \"short\"\n\
         \x20 max-output = \"16KiB\"\n\n\
         \x20 [runs]\n\
         \x20 keep = 20                        # run records kept (`heather show`); 0: none\n\n\
         \x20 [x]                              # repository tasks (listed by `heather env`)\n\
         \x20 test = { run = \"scripts/test\", about = \"Rust tests\" }\n\n",
    );
    out.push_str(&wrap(
        "Nothing in the file can weaken a verdict or select its meaning (a cache, stale images, \
         `-Z`): those are given on the command line. A key the file has no use for is refused \
         (error[cli/bad-config]), not skipped. `~/.heather/config.toml` may set `[defaults] format` \
         only, and never makes a directory a workspace.",
        0,
        0,
    ));
    out.push('\n');
    out
}

fn flag_json(flag: &Flag) -> String {
    let value = match flag.arity {
        Arity::Switch => json::null(),
        Arity::Value(kind, p) => json::object(&[
            ("kind", json::string(kind.as_str())),
            ("placeholder", json::string(p)),
            ("attached_only", json::bool(false)),
        ]),
        Arity::Optional(kind, p) => json::object(&[
            ("kind", json::string(kind.as_str())),
            ("placeholder", json::string(p)),
            ("attached_only", json::bool(true)),
        ]),
    };
    json::object(&[
        ("name", json::string(flag.name)),
        ("aliases", json::strings(flag.aliases.iter().copied())),
        ("value", value),
        ("repeatable", json::bool(flag.repeat)),
        ("group", json::string(flag.group.as_str())),
        ("effect", json::string(flag.effect.as_str())),
        ("daemon", json::string(flag.daemon.as_str())),
        ("hidden", json::bool(flag.hidden())),
        ("help", json::string(&flag.help.split_whitespace().collect::<Vec<_>>().join(" "))),
    ])
}

fn command_json(path: &[&Command]) -> String {
    let command = *path.last().expect("a command");
    let subcommands = command.subcommands.iter().map(|sub| {
        let mut p = path.to_vec();
        p.push(sub);
        command_json(&p)
    });
    json::object(&[
        ("name", json::string(command.name)),
        ("path", json::strings(path.iter().map(|c| c.name))),
        ("section", json::string(command.section.as_str())),
        ("about", json::string(command.about)),
        ("usage", json::string(&usage_line(path))),
        ("positionals", json::array(command.positionals.iter().map(|p| {
            json::object(&[("name", json::string(p.name)), ("help", json::string(&p.help.split_whitespace().collect::<Vec<_>>().join(" ")))])
        }))),
        ("min", json::number(command.min)),
        ("max", command.max.map_or_else(json::null, json::number)),
        ("double_dash", json::bool(command.double_dash)),
        ("flags", json::array(command.flags.iter().map(|f| flag_json(f)))),
        ("subcommands", json::array(subcommands)),
        ("examples", json::strings(command.examples.iter().copied())),
        ("notes", json::strings(command.notes.iter().copied())),
    ])
}

/// `heather help --json <command>`: one command's part of `spec_json`, with
/// the flags every command takes.
pub fn command_spec_json(path: &[&Command]) -> String {
    let mut out = json::object(&[
        ("schema", json::string("heather-cli-spec/1")),
        ("version", json::string(env!("CARGO_PKG_VERSION"))),
        ("global_flags", json::array(spec::GLOBAL_FLAGS.iter().map(|f| flag_json(f)))),
        ("path", json::strings(path.iter().map(|c| c.name))),
        ("command", command_json(path)),
    ]);
    out.push('\n');
    out
}

/// `heather help --json`: the whole interface as one JSON object.
pub fn spec_json() -> String {
    let env = spec::ENV.iter().map(|v| {
        json::object(&[
            ("name", json::string(v.name)),
            ("effect", json::string(v.effect.as_str())),
            ("daemon", json::string(v.daemon.as_str())),
            ("help", json::string(v.help)),
        ])
    });
    let codes = crate::explain::codes()
        .into_iter()
        .map(|(code, about)| json::object(&[("code", json::string(&code)), ("about", json::string(about))]));
    let mut out = json::object(&[
        ("schema", json::string("heather-cli-spec/1")),
        ("version", json::string(env!("CARGO_PKG_VERSION"))),
        ("global_flags", json::array(spec::GLOBAL_FLAGS.iter().map(|f| flag_json(f)))),
        ("commands", json::array(spec::COMMANDS.iter().map(|c| command_json(&[*c])))),
        ("env", json::array(env)),
        ("codes", json::array(codes)),
        ("topics", json::strings(TOPICS.iter().copied())),
        ("renamed", json::array(spec::RENAMED.iter().map(|(old, path)| {
            json::object(&[("old", json::string(old)), ("path", json::strings(path.iter().copied()))])
        }))),
        ("tasks", json::array(
            crate::config::discover(&std::env::current_dir().unwrap_or_default()).ok().flatten().into_iter().flat_map(|w| w.tasks).map(|t| {
                json::object(&[
                    ("name", json::string(&t.name)),
                    ("run", json::string(&t.run)),
                    ("about", t.about.as_deref().map_or_else(json::null, json::string)),
                ])
            }),
        )),
        ("profiles", json::array(crate::config::BUILTIN_PROFILES.iter().map(|(name, flags, about)| {
            json::object(&[("name", json::string(name)), ("flags", json::strings(flags.iter().copied())), ("about", json::string(about))])
        }))),
        ("z", json::array(spec::Z_SWITCHES.iter().map(|s| {
            json::object(&[("name", json::string(s.name)), ("values", json::strings(s.values.iter().copied())), ("alias", json::string(s.var)), ("help", json::string(s.help))])
        }))),
        ("traces", json::array(spec::TRACES.iter().map(|t| {
            let value = match t.value {
                spec::TraceValue::None => json::null(),
                spec::TraceValue::Optional(v) | spec::TraceValue::Required(v) => json::string(v),
            };
            json::object(&[
                ("name", json::string(t.name)),
                ("value", value),
                ("value_required", json::bool(matches!(t.value, spec::TraceValue::Required(_)))),
                ("alias", json::string(t.var)),
                ("help", json::string(t.help)),
            ])
        }))),
    ]);
    out.push('\n');
    out
}
