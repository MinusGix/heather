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

pub const TOPICS: &[&str] = &["env", "limits"];

/// The codes of the refusals the front door gives, for `help --json`.
pub const CODES: &[(&str, &str)] = &[
    ("cli/unknown-command", "no command (or help topic) by that name"),
    ("cli/unknown-flag", "the command takes no option by that name"),
    ("cli/missing-value", "an option that takes a value was given none"),
    ("cli/unexpected-value", "an option that takes no value was given one (`--cache=x`)"),
    ("cli/missing-argument", "the command needs more arguments"),
    ("cli/unexpected-argument", "the command takes fewer arguments"),
    ("cli/unknown-code", "`heather explain` was given a code no page answers"),
];

const WIDTH: usize = 100;

/// `usage: heather check [options] <file-or-dir>...`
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
            row(&mut out, c.name, c.about, column);
        }
    }
    out.push_str("\nGlobal options:\n");
    row(&mut out, &spelling(&spec::LIMITS), "resource limits for this process, e.g. `dev` (`heather help limits`)", column);
    row(&mut out, &spelling(&spec::HELP), spec::HELP.help, column);
    row(&mut out, "-V, --version", "print the version", column);
    out.push_str(
        "\n`heather help <command>` or `heather <command> --help` for a command's options.\n\
         `heather help --json` prints this whole interface as data.\n\
         Topics: `heather help env` (environment variables), `heather help limits` (resource rails).\n",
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
        caps this process with setrlimit, soft and hard, as `ulimit` would. Off unless asked for. \
        The flag wins over the variable.\n\n\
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
    ]);
    out.push('\n');
    out
}
