//! Every command, flag and environment variable of `heather`, declared once
//! (docs/infrastructure/cli-design.md §4, §10).
//!
//! A flag is a `static`, and a command lists the flags it takes. Two
//! commands that read a flag the same way share one declaration; where
//! commands grew different meanings under one name (`--json` is a switch for
//! `obligations` and a file for `dev probe`), each meaning is declared on its
//! own, and `tests.rs` keeps the list of those names, so a new one is a
//! decision rather than drift.
//!
//! What a command accepts here is what its parser accepted before the front
//! door existed: phase P0 changes no command line that worked.

use super::{Arity, Command, Daemon, Effect, Flag, Group, Kind, Positional, Section};

// ---------------------------------------------------------------------------
// Global flags: every command takes them, anywhere on the line.
// ---------------------------------------------------------------------------

pub static LIMITS: Flag = Flag {
    name: "--limits",
    aliases: &[],
    arity: Arity::Value(Kind::Spec, "<spec>"),
    repeat: true,
    group: Group::Advanced,
    effect: Effect::Resources,
    daemon: Daemon::Local,
    help: "resource limits for this process: `dev` (memory=8G,cpu=120,core=0), `off`, or a list such as \
           `memory=8G,cpu=600,core=0`, read left to right (`dev,cpu=600`); also HEATHER_LIMITS. \
           Inside a workspace whose `.heather/config.toml` sets `[defaults] limits`, that is the default. \
           See `heather help limits`",
};

pub static HELP: Flag = Flag {
    name: "--help",
    aliases: &["-h"],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Advanced,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "print help: `-h` a summary, `--help` everything",
};

/// `-P <profile>`: expanded by the front door into its flags
/// (`crate::config::profile_flags`), so no command reads it.
pub static PROFILE: Flag = Flag {
    name: "-P",
    aliases: &["--profile"],
    arity: Arity::Value(Kind::Name, "<profile>"),
    repeat: true,
    group: Group::Common,
    effect: Effect::Weakens,
    daemon: Daemon::Forward,
    help: "a named bundle of flags: `exact` (the default), `cached` (`--cache`), `inner` \
           (`--cache --accept-stale-images`), or one of the workspace's own \
           (`.heather/config.toml`). See `heather help profiles`",
};

/// `-Z <name>=<value>`: a switch that selects what a run means. Set as its
/// old variable ([`Z_SWITCHES`]) before the command starts, and named in
/// the run's assurance record.
pub static Z: Flag = Flag {
    name: "-Z",
    aliases: &[],
    arity: Arity::Value(Kind::Spec, "<name>=<value>"),
    repeat: true,
    group: Group::Advanced,
    effect: Effect::Selects,
    daemon: Daemon::Local,
    help: "an unstable switch that selects what a run means (`-Z lexer=linked`); each one in effect \
           is named beside the verdict. `heather help -Z` lists them",
};

/// `--trace <a,b>`: diagnostic output that never changes a verdict.
pub static TRACE: Flag = Flag {
    name: "--trace",
    aliases: &[],
    arity: Arity::Value(Kind::List, "<name[=value],...>"),
    repeat: true,
    group: Group::Advanced,
    effect: Effect::Presentation,
    daemon: Daemon::Local,
    help: "print what a part of the run does, on stderr (`--trace read,optimize`); also \
           HEATHER_TRACE. `heather help --trace` lists them",
};

/// `--ignore-toolchain`: run even if `heather.toml` or `heather-toolchain`
/// pins a different Heather version.
pub static IGNORE_TOOLCHAIN: Flag = Flag {
    name: "--ignore-toolchain",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Advanced,
    effect: Effect::Selects,
    daemon: Daemon::Local,
    help: "run even when `heather.toml` or `heather-toolchain` pins a different Heather version",
};

pub static GLOBAL_FLAGS: &[&Flag] = &[&LIMITS, &PROFILE, &Z, &TRACE, &IGNORE_TOOLCHAIN, &HELP];

// ---------------------------------------------------------------------------
// Flags shared by several commands.
// ---------------------------------------------------------------------------

pub static SEARCH: Flag = Flag {
    name: "-L",
    aliases: &[],
    arity: Arity::Value(Kind::Dir, "<dir>"),
    repeat: true,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::Forward,
    help: "add a directory to the module search path (default: `lib/std` and `lib`, where they exist)",
};

pub static CACHE: Flag = Flag {
    name: "--cache",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Cache,
    effect: Effect::Weakens,
    daemon: Daemon::Forward,
    help: "use the content-addressed cache: declarations a previous run recorded as kernel-accepted \
           skip the kernel, and module images replay; the result line says so and counts what it trusted",
};

pub static NO_CACHE: Flag = Flag {
    name: "--no-cache",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Cache,
    effect: Effect::Presentation,
    daemon: Daemon::Forward,
    help: "check everything directly against this build's kernel with no cache (the default of `heather verify`)",
};

pub static CACHE_DIR: Flag = Flag {
    name: "--cache-dir",
    aliases: &[],
    arity: Arity::Value(Kind::Dir, "<dir>"),
    repeat: false,
    group: Group::Cache,
    effect: Effect::Weakens,
    daemon: Daemon::Forward,
    help: "the cache's directory (default: HEATHER_CACHE_DIR, else the built-in default); implies `--cache`",
};

pub static ACCEPT_STALE_CHECK: Flag = Flag {
    name: "--accept-stale-images",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Cache,
    effect: Effect::Weakens,
    daemon: Daemon::Forward,
    help: "replay module images another build of the compiler wrote (kernel-rechecked, reported per module) \
           instead of rebuilding them; implies `--cache`. For the inner loop after editing the compiler; \
           a final check runs without it",
};

pub static ACCEPT_STALE: Flag = Flag {
    name: "--accept-stale-images",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Cache,
    effect: Effect::Weakens,
    daemon: Daemon::Forward,
    help: "replay module images another build of the compiler wrote (kernel-rechecked) instead of rebuilding them",
};

pub static KERNEL_WORKERS: Flag = Flag {
    name: "--kernel-workers",
    aliases: &[],
    arity: Arity::Value(Kind::Count, "<n>"),
    repeat: false,
    group: Group::Advanced,
    effect: Effect::Resources,
    daemon: Daemon::Forward,
    help: "check proofs on n kernel worker threads (default: HEATHER_KERNEL_WORKERS, else 8); 1 is the serial gate",
};

pub static TIMINGS: Flag = Flag {
    name: "--timings",
    aliases: &["--item-timings"],
    arity: Arity::Value(Kind::File, "<file.tsv>"),
    repeat: false,
    group: Group::Output,
    effect: Effect::Output,
    daemon: Daemon::Forward,
    help: "write the attribution table, a row per declaration, module and run (`-` for stderr; also \
           HEATHER_TIMINGS); read it with `scripts/timings`. A run stopped at a rail still leaves its \
           closed rows, and `<stem>.open.tsv` names what was running",
};

pub static USE_DAEMON: Flag = Flag {
    name: "--daemon",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Daemon,
    effect: Effect::Resources,
    daemon: Daemon::Client,
    help: "send this run to the resident daemon even where it would otherwise run in this process",
};

pub static NO_DAEMON: Flag = Flag {
    name: "--no-daemon",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Daemon,
    effect: Effect::Resources,
    daemon: Daemon::Client,
    help: "run in this process, never in a resident daemon (also HEATHER_NO_DAEMON=1)",
};

pub static SOCKET: Flag = Flag {
    name: "--socket",
    aliases: &[],
    arity: Arity::Value(Kind::Path, "<path>"),
    repeat: false,
    group: Group::Daemon,
    effect: Effect::Location,
    daemon: Daemon::Client,
    help: "the daemon's socket (default: HEATHER_DAEMON_SOCKET, else the per-user default)",
};

pub static SUPPORT_DIR: Flag = Flag {
    name: "--support-dir",
    aliases: &[],
    arity: Arity::Value(Kind::Dir, "<dir>"),
    repeat: false,
    group: Group::Native,
    effect: Effect::Location,
    daemon: Daemon::Forward,
    help: "the native support library (default: HEATHER_LIB_DIR, then `<exe>/../share/heather/lib`, then `./lib`)",
};

pub static JSON: Flag = Flag {
    name: "--json",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::Forward,
    help: "print the result as JSON",
};

pub static DENY_AXIOMS: Flag = Flag {
    name: "--deny-axioms",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Selects,
    daemon: Daemon::Forward,
    help: "refuse any proved or computing declaration that reaches a user axiom (the axiom itself is a policy input, not an error)",
};

pub static REVIEW: Flag = Flag {
    name: "--review",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Selects,
    daemon: Daemon::Forward,
    help: "run the review-mode lints too (a second elaboration per written match motive)",
};

pub static MEANING_CHECK: Flag = Flag {
    name: "--meaning-check",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Advanced,
    effect: Effect::Selects,
    daemon: Daemon::Forward,
    help: "refuse a structurally recursive `fn` whose compiled definition does not unfold to its source \
           (only what this run elaborates; a module replayed from the cache is not checked again)",
};

pub static EXPECTATIONS: Flag = Flag {
    name: "--expectations",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Selects,
    daemon: Daemon::Forward,
    help: "read `// expect-error: <reason>` directives: a declaration under one must be refused for that reason, \
           and then is not an error",
};

pub static ONLY: Flag = Flag {
    name: "--only",
    aliases: &[],
    arity: Arity::Value(Kind::List, "<decl>[,<decl>...]"),
    repeat: true,
    group: Group::Cache,
    effect: Effect::Weakens,
    daemon: Daemon::Forward,
    help: "elaborate and kernel-check only these declarations over the module's replayed prefix, publish nothing, \
           and label the run as partial; needs `--cache`",
};

pub static WORLD_IGNORED: Flag = Flag {
    name: "--world",
    aliases: &[],
    arity: Arity::Value(Kind::Dir, "<dir>"),
    repeat: false,
    group: Group::Internal,
    effect: Effect::Internal,
    daemon: Daemon::Forward,
    help: "accepted and ignored: every module is now checked over its own closure (docs/infrastructure/module-dag-design.md)",
};

/// `--plan`: what a check would do, and what it cost last time, without
/// doing it (docs/infrastructure/cli-design.md §7.6).
pub static PLAN: Flag = Flag {
    name: "--plan",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Build,
    effect: Effect::Presentation,
    daemon: Daemon::Local,
    help: "check nothing: say how many modules would replay from images and how many be elaborated, \
           what the last recorded check of these targets cost, and the CPU rail it would run under",
};

/// `--dry-run`: say what `fix` would change, write nothing.
pub static DRY_RUN: Flag = Flag {
    name: "--dry-run",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Presentation,
    daemon: Daemon::Local,
    help: "say which files the fixes would change, and write nothing",
};

/// `--diff`: print `fix`'s edits as a unified diff.
pub static DIFF: Flag = Flag {
    name: "--diff",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Presentation,
    daemon: Daemon::Local,
    help: "print the edits as a unified diff, on stdout",
};

/// The same two on `check`, where `heather fix` puts them: accepted with
/// `--fix`, listed under `fix` only.
pub static CHECK_DRY_RUN: Flag = Flag { group: Group::Internal, ..DRY_RUN };
pub static CHECK_DIFF: Flag = Flag { group: Group::Internal, ..DIFF };

/// What a declaration target adds beside its `--only`: a module with no
/// stored image to replay the prefix from is checked whole (and stored)
/// rather than refused. Not for typing: the front door writes it.
pub static ONLY_FALLBACK: Flag = Flag {
    name: "--only-fallback",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Internal,
    effect: Effect::Presentation,
    daemon: Daemon::Local,
    help: "with `--only`: check a module with no stored image whole, storing it, rather than refuse",
};

/// `show --all-warnings`: the run's imported modules' warnings too.
pub static SHOW_ALL_WARNINGS: Flag = Flag {
    daemon: Daemon::Local,
    help: "print the warnings of imported modules too, which the run did not print",
    ..ALL_WARNINGS
};

/// `--all-warnings`: the warnings of imported modules too.
pub static ALL_WARNINGS: Flag = Flag {
    name: "--all-warnings",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::Forward,
    help: "print the warnings of imported modules too (by default only the targets' are printed;            the run's record keeps them all)",
};

pub static FIX: Flag = Flag {
    name: "--fix",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Action,
    daemon: Daemon::Local,
    help: "apply mechanically fixable lint edits to the files named, then check them again; \
           every file is restored if the result does not check",
};

pub static BUILD_JOBS: Flag = Flag {
    name: "--build-jobs",
    aliases: &[],
    arity: Arity::Value(Kind::Count, "<n>"),
    repeat: false,
    group: Group::Build,
    effect: Effect::Resources,
    daemon: Daemon::Local,
    help: "first build every module of the load that has no image, over n worker processes, longest chain first; \
           the check that follows replays. Needs `--cache`",
};

pub static BUILD_ONLY: Flag = Flag {
    name: "--build-only",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Build,
    effect: Effect::Action,
    daemon: Daemon::Local,
    help: "stop after `--build-jobs`' builds",
};

pub static BUILD_FIRST: Flag = Flag {
    name: "--build-first",
    aliases: &[],
    arity: Arity::Value(Kind::Dir, "<dir>"),
    repeat: true,
    group: Group::Build,
    effect: Effect::Resources,
    daemon: Daemon::Local,
    help: "among modules ready to build, start those below this directory (and their closures) first",
};

pub static BUILD_TIMES: Flag = Flag {
    name: "--build-times",
    aliases: &[],
    arity: Arity::Value(Kind::File, "<file.tsv>"),
    repeat: false,
    group: Group::Build,
    effect: Effect::Output,
    daemon: Daemon::Local,
    help: "write a row per module `--build-jobs` built: when it became ready, started and finished, and the import that readied it",
};

pub static UNBUILT: Flag = Flag {
    name: "--unbuilt",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Build,
    effect: Effect::Presentation,
    daemon: Daemon::Local,
    help: "name the modules of the load that have no image yet, one per line, and exit 1 if there are any; \
           elaborates nothing. Needs `--cache`",
};

pub static BUILD_WORKER: Flag = Flag {
    name: "--build-worker",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Internal,
    effect: Effect::Internal,
    daemon: Daemon::Local,
    help: "build the modules the `--build-jobs` scheduler names on standard input (the scheduler starts it)",
};

pub static CHECK_FLAGS: &[&Flag] = &[
    &SEARCH, &CACHE, &NO_CACHE, &CACHE_DIR, &ACCEPT_STALE_CHECK, &ONLY,
    &DENY_AXIOMS, &REVIEW, &EXPECTATIONS, &FIX, &MEANING_CHECK,
    &TIMINGS, &FORMAT, &CHECK_JSON, &MAX_OUTPUT, &KERNEL_WORKERS,
    &BUILD_JOBS, &BUILD_ONLY, &BUILD_FIRST, &BUILD_TIMES, &UNBUILT, &BUILD_WORKER,
    &USE_DAEMON, &NO_DAEMON, &SOCKET, &WORLD_IGNORED, &SOURCE, &IMPORT, &CHECK_DRY_RUN, &CHECK_DIFF, &PLAN,
    &ALL_WARNINGS, &ONLY_FALLBACK,
];

/// `heather fix`: `check --fix` as a verb (docs/infrastructure/cli-design.md §3).
pub static FIX_COMMAND: Command = Command {
    name: "fix",
    section: Section::Check,
    about: "apply the fixes lints offer, then check the files again",
    positionals: &[Positional {
        name: "<target>...",
        help: "what `check` takes; the fixes go into the files named (and a directory's files), never into their imports",
    }],
    min: 1,
    max: None,
    min_unless: &[],
    flags: &[&SEARCH, &CACHE, &CACHE_DIR, &ACCEPT_STALE_CHECK, &REVIEW, &DRY_RUN, &DIFF, &ALL_WARNINGS, &TIMINGS, &KERNEL_WORKERS, &NO_DAEMON],
    subcommands: &[],
    double_dash: false,
    examples: &["heather fix lib/std/data/list.hthr", "heather fix --review --dry-run --diff lib/std/data/list.hthr"],
    notes: &[
        "`fix` is `check --fix`: the files are written only when the check passes, then checked again, \
         up to six passes; every file is restored if the result does not check. `--dry-run` writes nothing \
         and says what one pass would change (`--diff` shows it).",
    ],
};

/// `-e <source>`: check this text as a module of its own
/// (docs/infrastructure/cli-design.md §7.5). `-` as a target reads it from stdin.
pub static SOURCE: Flag = Flag {
    name: "-e",
    aliases: &["--source"],
    arity: Arity::Value(Kind::Text, "<source>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::Local,
    help: "check this source as a module of its own, shown as `<-e>` (`-` as the target reads it from stdin, \
           shown as `<stdin>`); nothing else is checked beside it",
};

/// `--import <module,...>`: what the `-e` or stdin source imports.
pub static IMPORT: Flag = Flag {
    name: "--import",
    aliases: &[],
    arity: Arity::Value(Kind::List, "<module,...>"),
    repeat: true,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::Local,
    help: "a module the `-e` or stdin source imports, as if it began with `import <module>;` \
           (written ahead of it on its first line)",
};

/// `--max-output`: how much of `check`'s diagnostics to print.
pub static MAX_OUTPUT: Flag = Flag {
    name: "--max-output",
    aliases: &[],
    arity: Arity::Value(Kind::Bytes, "<size>"),
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::Forward,
    help: "print at most this much of the diagnostics (`16KiB`, `4096`), in whole diagnostics and in \
           the order reported; a note says how many were held back. Verdicts and the end are always \
           printed, and the run's record (`heather show run:last`) keeps every diagnostic",
};

/// `--format`: how `check` prints its run (`crates/cli/src/report.rs`).
pub static FORMAT: Flag = Flag {
    name: "--format",
    aliases: &[],
    arity: Arity::Value(Kind::Text, "<human|short|json>"),
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::Forward,
    help: "how to print the run: `human` (the default), `short` (one line per diagnostic and per target, \
           on stdout) or `json` (one event per line on stdout: notices, diagnostics with their codes, a \
           verdict per target, an end). The format never changes the verdict or the exit code",
};

/// `check`'s `--json`. `check` reads its options with the parser
/// `obligations` and `axioms` share, so it always accepted their `--json`;
/// it now means what it says there.
pub static CHECK_JSON: Flag = Flag {
    name: "--json",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::Forward,
    help: "the same as `--format json`",
};

// ---------------------------------------------------------------------------
// The commands.
// ---------------------------------------------------------------------------

pub static CHECK: Command = Command {
    name: "check",
    section: Section::Check,
    about: "elaborate and kernel-check files and everything they import",
    positionals: &[Positional {
        name: "<target>...",
        help: "a `.hthr` file, checked with its import closure; a directory, whose `.hthr` files are checked as one \
               deduplicated closure; a module (`list`); a declaration (`list::List::len_append`, with the cache); \
               `file.hthr:<line>`, the declaration around that line; `@failed`, what the last check refused; \
               `@changed`, the `.hthr` files git sees changed; or `-`, source read from stdin",
    }],
    min: 1,
    max: None,
    min_unless: &["--build-worker", "-e"],
    flags: CHECK_FLAGS,
    subcommands: &[],
    double_dash: false,
    examples: &[
        "heather check lib/std/data/list.hthr",
        "heather check --cache --accept-stale-images --only List::len_append lib/std/data/list.hthr",
        "heather check --cache --expectations lib/_tests",
        "heather check list",
        "heather check -P inner list::List::len_append",
        "heather check -e 'theorem t(): Cons(1, Nil<Nat>).len() = 1 { refl }' --import list",
    ],
    notes: &[
        "Exit codes: 0 every file checked; 1 some file had diagnostics; 2 the run itself failed \
         (usage, an unreadable file, an import that does not resolve, a cycle).",
        "An unflagged `heather check` is the merge gate: every declaration faces this build's kernel. \
         With `--cache`, `--accept-stale-images` or `--only` the ok line says so and counts what was trusted.",
        "Diagnostics go to stderr, ok lines to stdout. Output is plain when redirected, with NO_COLOR, or TERM=dumb.",
    ],
};

pub static GOALS: Command = Command {
    name: "goals",
    section: Section::Check,
    about: "check targets and print their open goals, each with its context",
    positionals: &[Positional {
        name: "<target>...",
        help: "what `check` takes: a file, a directory, a module (`list`), a declaration \
               (`list::List::len_append`, with the cache), `file.hthr:<line>`, `@failed`, `@changed` or `-` (stdin)",
    }],
    min: 1,
    max: None,
    min_unless: &["-e"],
    flags: &[
        &SEARCH, &CACHE, &CACHE_DIR, &ACCEPT_STALE_CHECK, &ONLY, &EXPECTATIONS, &TIMINGS, &FORMAT, &CHECK_JSON,
        &MAX_OUTPUT, &KERNEL_WORKERS, &NO_DAEMON, &SOURCE, &IMPORT,
    ],
    subcommands: &[],
    double_dash: false,
    examples: &["heather goals lib/std/data/list.hthr", "heather goals -P inner list::List::len_append", "heather goals --format short list"],
    notes: &[
        "Each open goal (`?name`, a `decreasing` obligation) is printed with its statement and the \
         hypotheses in scope, and every other error on one line; warnings are left out. `--format json` \
         is `check`'s event stream, whose diagnostics carry the goals as data. Exit codes are `check`'s: \
         1 while any goal is open.",
    ],
};

pub static OBLIGATIONS: Command = Command {
    name: "obligations",
    section: Section::Check,
    about: "list each obligation-bearing field of every declaration, with its statement",
    positionals: &[Positional { name: "<target>...", help: "the files whose declarations are listed (each is checked first): a file, a module (`list`), `@failed` or `@changed`" }],
    min: 1,
    max: None,
    min_unless: &[],
    flags: &[&SEARCH, &CACHE, &CACHE_DIR, &ACCEPT_STALE_CHECK, &JSON, &DENY_AXIOMS, &REVIEW, &EXPECTATIONS, &MEANING_CHECK, &TIMINGS, &KERNEL_WORKERS, &USE_DAEMON, &NO_DAEMON, &SOCKET, &WORLD_IGNORED],
    subcommands: &[],
    double_dash: false,
    examples: &["heather obligations --json lib/std/num/nat.hthr"],
    notes: &["One row per field: owner, `::` path, field, state (supplied or defaulted), provenance and the statement as source text."],
};

pub static AXIOMS: Command = Command {
    name: "axioms",
    section: Section::Check,
    about: "list the axioms a declaration depends on, directly or through others",
    positionals: &[
        Positional { name: "<target>", help: "the declaration whose axiom footprint is listed" },
        Positional { name: "<file-or-dir>...", help: "where it is declared, as for `check`" },
    ],
    min: 2,
    max: None,
    min_unless: &[],
    flags: &[&SEARCH, &CACHE, &CACHE_DIR, &ACCEPT_STALE_CHECK, &JSON, &DENY_AXIOMS, &REVIEW, &EXPECTATIONS, &MEANING_CHECK, &TIMINGS, &KERNEL_WORKERS, &USE_DAEMON, &NO_DAEMON, &SOCKET, &WORLD_IGNORED],
    subcommands: &[],
    double_dash: false,
    examples: &["heather axioms List::len_append --json lib/std/data/list.hthr"],
    notes: &[],
};

pub static EXPLAIN_IMPORT: Command = Command {
    name: "explain-import",
    section: Section::Check,
    about: "explain what each direct import of a module contributes",
    positionals: &[
        Positional { name: "<file>", help: "the module file to inspect" },
        Positional { name: "[module]", help: "optional direct import name, alias, or leaf to filter by" },
    ],
    min: 1,
    max: Some(2),
    min_unless: &[],
    flags: &[&SEARCH, &JSON],
    subcommands: &[],
    double_dash: false,
    examples: &[
        "heather explain-import lib/std/data/list.hthr",
        "heather explain-import docs/showcase/calc_parser.hthr omega",
    ],
    notes: &["Reads the forward view of the same semantic table that drives `lint/unused-import`."],
};

pub static INTERVAL_MS: Flag = Flag {
    name: "--interval-ms",
    aliases: &[],
    arity: Arity::Value(Kind::Count, "<ms>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Resources,
    daemon: Daemon::None,
    help: "how often to look for changed files (default 100)",
};

pub static WATCH: Command = Command {
    name: "watch",
    section: Section::Check,
    about: "check, then check again each time a file of the load changes",
    positionals: &[Positional { name: "<target>...", help: "what `check` takes, except `-`" }],
    min: 1,
    max: None,
    min_unless: &[],
    flags: &[
        &INTERVAL_MS,
        &SEARCH, &CACHE, &CACHE_DIR, &ACCEPT_STALE_CHECK, &ONLY,
        &DENY_AXIOMS, &REVIEW, &EXPECTATIONS, &FIX, &MEANING_CHECK,
        &TIMINGS, &FORMAT, &CHECK_JSON, &KERNEL_WORKERS,
        &BUILD_JOBS, &BUILD_ONLY, &BUILD_FIRST, &BUILD_TIMES, &UNBUILT, &BUILD_WORKER,
        &USE_DAEMON, &NO_DAEMON, &SOCKET, &WORLD_IGNORED, &ALL_WARNINGS,
    ],
    subcommands: &[],
    double_dash: false,
    examples: &["heather watch --cache lib/std/data/list.hthr"],
    notes: &["Keeps the elaborated prelude and caches resident between checks, as the daemon does."],
};

pub static EVAL_TYPE: Flag = Flag {
    name: "--type",
    aliases: &[],
    arity: Arity::Value(Kind::Text, "<type>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::Forward,
    help: "the type the term is checked at, for a term that only checks (a list literal, a numeral meant as another type)",
};

pub static EVAL_LIMIT: Flag = Flag {
    name: "--limit",
    aliases: &[],
    arity: Arity::Value(Kind::Count, "<n>"),
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::Forward,
    help: "print at most n nodes of the value (default 65536); what was cut is said (not `--limits`, the resource rails)",
};

pub static EVAL_CHECK: Flag = Flag {
    name: "--check",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Output,
    effect: Effect::Action,
    daemon: Daemon::Forward,
    help: "print the value only once the kernel decides by `refl` that it is the term's (types read by encoding; a cut read is refused)",
};

pub static EVAL: Command = Command {
    name: "eval",
    section: Section::Check,
    about: "evaluate a closed term in a file's scope and print its value",
    positionals: &[
        Positional { name: "<file.hthr>", help: "the file whose declarations the term may name" },
        Positional { name: "<term>", help: "the term; one that starts with `-` follows a `--`" },
    ],
    min: 2,
    max: Some(2),
    min_unless: &[],
    flags: &[&EVAL_TYPE, &EVAL_LIMIT, &EVAL_CHECK, &SEARCH, &CACHE, &CACHE_DIR, &ACCEPT_STALE, &KERNEL_WORKERS, &USE_DAEMON, &NO_DAEMON, &SOCKET],
    subcommands: &[],
    double_dash: true,
    examples: &["heather eval lib/std/data/list.hthr 'Cons(1, Nil<Nat>).len()'", "heather eval lib/std/num/nat.hthr --type Int -- -1"],
    notes: &[],
};

pub static FMT_CHECK: Flag = Flag {
    name: "--check",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "write nothing: name each file that would change, and exit 1 if any would",
};

pub static FMT: Command = Command {
    name: "fmt",
    section: Section::Check,
    about: "normalize the whitespace of Heather source in place",
    positionals: &[Positional { name: "<file-or-dir>...", help: "files, or directories searched for `.hthr` files" }],
    min: 1,
    max: None,
    min_unless: &[],
    flags: &[&FMT_CHECK],
    subcommands: &[],
    double_dash: false,
    examples: &["heather fmt lib/std/data/list.hthr", "heather fmt --check lib"],
    notes: &["Lexes and parses but never checks: it works on source that does not compile yet."],
};

pub static COMPILE_OUT_S: Flag = Flag {
    name: "-o",
    aliases: &[],
    arity: Arity::Value(Kind::File, "<output.s>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Output,
    daemon: Daemon::Forward,
    help: "the assembly to write (a `.s` file); its certificate is written beside it",
};

pub static REFLECT_OUT: Flag = Flag {
    name: "-o",
    aliases: &[],
    arity: Arity::Value(Kind::File, "<output.hthr>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Output,
    daemon: Daemon::Forward,
    help: "the program module to write, a `.hthr` file named by an identifier",
};

pub static SYMBOL: Flag = Flag {
    name: "--symbol",
    aliases: &[],
    arity: Arity::Value(Kind::Name, "<name>"),
    repeat: false,
    group: Group::Native,
    effect: Effect::Input,
    daemon: Daemon::Forward,
    help: "the label, where it is not the one the function's name derives",
};

pub static ENTRY: Flag = Flag {
    name: "--entry",
    aliases: &[],
    arity: Arity::Value(Kind::Name, "<module>::<function>"),
    repeat: true,
    group: Group::Native,
    effect: Effect::Input,
    daemon: Daemon::Forward,
    help: "another function of the program to export beside the function",
};

pub static STACK_BYTES: Flag = Flag {
    name: "--stack",
    aliases: &[],
    arity: Arity::Value(Kind::Bytes, "<bytes>"),
    repeat: false,
    group: Group::Native,
    effect: Effect::Input,
    daemon: Daemon::Forward,
    help: "the stack a recursive function may ask for below its return address",
};

pub static EXPLAIN_OPTIMIZER: Flag = Flag {
    name: "--explain-optimizer",
    aliases: &[],
    arity: Arity::Optional(Kind::Text, "all"),
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::Forward,
    help: "show applied optimizer passes and rules. `=all` adds rejected candidates",
};

pub static COMPILE_X86: Command = Command {
    name: "x86",
    section: Section::Native,
    about: "compile a `runtime fn` (the legacy native surface) to x86-64 assembly with a kernel-checked certificate; new code is an `owned fn`, built by `build`",
    positionals: &[
        Positional { name: "<file.hthr>", help: "the module that declares the function" },
        Positional { name: "<function>", help: "the function: a name, or a method's path (`Type::method`)" },
    ],
    min: 2,
    max: Some(2),
    min_unless: &[],
    flags: &[&COMPILE_OUT_S, &SYMBOL, &ENTRY, &STACK_BYTES, &EXPLAIN_OPTIMIZER, &SUPPORT_DIR, &SEARCH, &CACHE_DIR, &ACCEPT_STALE, &TIMINGS, &KERNEL_WORKERS, &USE_DAEMON, &NO_DAEMON, &SOCKET],
    subcommands: &[],
    double_dash: false,
    examples: &["heather native x86 lib/native/native_tool_words.hthr raise_letter -o raise_letter.s"],
    notes: &["Rows of `crates/linked/generated/EXPORTS.tsv` are built with this; new compiled code uses `owned fn` and `native owned`."],
};

pub static REFLECT: Command = Command {
    name: "reflect",
    section: Section::Native,
    about: "write a `runtime fn`'s compiled program as a Heather module",
    positionals: &[
        Positional { name: "<file.hthr>", help: "the module that declares the function" },
        Positional { name: "<function>", help: "the function, by its name" },
    ],
    min: 2,
    max: Some(2),
    min_unless: &[],
    flags: &[&REFLECT_OUT, &STACK_BYTES, &SUPPORT_DIR, &SEARCH, &CACHE_DIR, &ACCEPT_STALE, &TIMINGS, &KERNEL_WORKERS, &USE_DAEMON, &NO_DAEMON, &SOCKET],
    subcommands: &[],
    double_dash: false,
    examples: &["heather native reflect lib/native/native_tool_words.hthr raise_letter -o raise_letter.hthr"],
    notes: &[],
};

pub static THROUGH: Flag = Flag {
    name: "--through",
    aliases: &[],
    arity: Arity::Value(Kind::Name, "<module>"),
    repeat: false,
    group: Group::Build,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "stop after this module, so a long closure can be built one module per process",
};

pub static LIST_ORDER: Flag = Flag {
    name: "--list",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Build,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "print the order the modules would be checked in, and check nothing",
};

pub static WARM_UNBUILT: Flag = Flag {
    name: "--unbuilt",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Build,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "print the modules in that order that have no image in the store yet, and check nothing",
};

pub static CACHE_DIR_STORE: Flag = Flag {
    name: "--cache-dir",
    aliases: &[],
    arity: Arity::Value(Kind::Dir, "<dir>"),
    repeat: false,
    group: Group::Cache,
    effect: Effect::Weakens,
    daemon: Daemon::None,
    help: "the store to build into (needed unless `--list`)",
};

pub static WARM_NATIVE: Command = Command {
    name: "warm",
    section: Section::Native,
    about: "check the modules `native x86` would check for these sources, into the store, and nothing else",
    positionals: &[Positional { name: "<file.hthr>...", help: "the sources whose closures are checked" }],
    min: 1,
    max: None,
    min_unless: &[],
    flags: &[&CACHE_DIR_STORE, &THROUGH, &LIST_ORDER, &WARM_UNBUILT, &ACCEPT_STALE, &SUPPORT_DIR, &SEARCH, &KERNEL_WORKERS],
    subcommands: &[],
    double_dash: false,
    examples: &["heather native warm lib/native/native_tool_words.hthr --cache-dir target/decl-cache --unbuilt"],
    notes: &["`scripts/test` warms the store with this before the native tests, so no test builds a whole closure under one rail."],
};

pub static ELF_OUT: Flag = Flag {
    name: "-o",
    aliases: &[],
    arity: Arity::Value(Kind::File, "<output>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Output,
    daemon: Daemon::Forward,
    help: "the executable to write",
};

pub static ELF_STACK: Flag = Flag {
    name: "--stack",
    aliases: &[],
    arity: Arity::Value(Kind::Text, "system|segment"),
    repeat: false,
    group: Group::Native,
    effect: Effect::Input,
    daemon: Daemon::Forward,
    help: "where the program's stack is: the system's, or a segment of the executable's own",
};

pub static WORLD_ELF: Flag = Flag {
    name: "--world",
    aliases: &[],
    arity: Arity::Value(Kind::Dir, "<dir>"),
    repeat: false,
    group: Group::Internal,
    effect: Effect::Internal,
    daemon: Daemon::Forward,
    help: "accepted and ignored: every module is checked over its own closure",
};

pub static WRITE_ELF: Command = Command {
    name: "elf",
    section: Section::Native,
    about: "write a program as a Linux x86-64 executable, with its kernel-checked certificate",
    positionals: &[
        Positional { name: "<file.hthr>", help: "the module that declares the program" },
        Positional { name: "[<program>]", help: "the program's declaration (default `main::source`)" },
    ],
    min: 1,
    max: Some(2),
    min_unless: &[],
    flags: &[&ELF_OUT, &ELF_STACK, &SEARCH, &CACHE_DIR, &ACCEPT_STALE, &TIMINGS, &KERNEL_WORKERS, &USE_DAEMON, &NO_DAEMON, &SOCKET, &WORLD_ELF],
    subcommands: &[],
    double_dash: false,
    examples: &["heather native elf examples/utf8/utf8check.hthr -o utf8check"],
    notes: &[],
};

pub static OWNED_ELF: Flag = Flag {
    name: "--elf",
    aliases: &[],
    arity: Arity::Value(Kind::File, "<output>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Output,
    daemon: Daemon::Forward,
    help: "write a runnable executable",
};

pub static OWNED_ASM: Flag = Flag {
    name: "--asm",
    aliases: &["-o"],
    arity: Arity::Value(Kind::File, "<output.s>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Output,
    daemon: Daemon::Forward,
    help: "write the assembly",
};

pub static OWNED_STACK: Flag = Flag {
    name: "--stack",
    aliases: &[],
    arity: Arity::Value(Kind::Bytes, "<bytes>"),
    repeat: false,
    group: Group::Native,
    effect: Effect::Input,
    daemon: Daemon::Forward,
    help: "the stack the program may use, at least 8 bytes",
};

pub static OWNED_ARENA: Flag = Flag {
    name: "--arena",
    aliases: &[],
    arity: Arity::Value(Kind::Bytes, "<bytes>"),
    repeat: false,
    group: Group::Native,
    effect: Effect::Input,
    daemon: Daemon::Forward,
    help: "the arena the program's buffers live in, below 2^40 bytes",
};

pub static OWNED_ARG: Flag = Flag {
    name: "--arg",
    aliases: &[],
    arity: Arity::Value(Kind::Text, "<value>"),
    repeat: true,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::Forward,
    help: "an argument for `--run` or `--report`, one per parameter, in order",
};

pub static OWNED_REPORT: Flag = Flag {
    name: "--report",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::Forward,
    help: "build a harness that reports the function's results for the `--arg` values",
};

pub static OWNED_RUN: Flag = Flag {
    name: "--run",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Action,
    daemon: Daemon::Forward,
    help: "run the compiled function on the `--arg` values and print its results",
};

pub static NO_CERTIFY: Flag = Flag {
    name: "--no-certify",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Advanced,
    effect: Effect::Weakens,
    daemon: Daemon::Forward,
    help: "skip the certificate: the output is not kernel-checked against the source",
};

pub static NO_OPTIMIZE: Flag = Flag {
    name: "--no-optimize",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Advanced,
    effect: Effect::Selects,
    daemon: Daemon::Forward,
    help: "compile without the verified optimizer",
};

pub static OWNED_EXPLAIN_OPTIMIZER: Flag = Flag {
    name: "--explain-optimizer",
    aliases: &[],
    arity: Arity::Optional(Kind::Text, "all|json"),
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::Forward,
    help: "show applied optimizer passes, pass-impact waterfall, and hotspots (`=all` adds rejected candidates; `=json` prints `heather.perf.explain.v1` JSON)",
};

pub static OWNED_ASM_DIR: Flag = Flag {
    name: "--asm-dir",
    aliases: &[],
    arity: Arity::Value(Kind::Dir, "<dir>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Output,
    daemon: Daemon::Forward,
    help: "write assembly and a separate checked certificate per function in an existing directory. Additional function names share the source and imports. Stops at the first error, keeping completed exports",
};

pub static COMPILE_OWNED: Command = Command {
    name: "owned",
    section: Section::Native,
    about: "the compiler under `build` and `run`, with all of its options (executable, assembly, report, stack and arena sizes, symbol name)",
    positionals: &[
        Positional { name: "<file.hthr>", help: "the module that declares the function" },
        Positional { name: "<function>", help: "the `owned fn`, or one or more names with --asm-dir" },
    ],
    min: 2,
    max: None,
    min_unless: &[],
    flags: &[&OWNED_ELF, &OWNED_ASM, &OWNED_ASM_DIR, &SYMBOL, &OWNED_STACK, &OWNED_ARENA, &OWNED_ARG, &OWNED_REPORT, &OWNED_RUN, &NO_CERTIFY, &NO_OPTIMIZE, &OWNED_EXPLAIN_OPTIMIZER, &SEARCH, &CACHE, &CACHE_DIR, &ACCEPT_STALE, &KERNEL_WORKERS, &USE_DAEMON, &NO_DAEMON, &SOCKET],
    subcommands: &[],
    double_dash: false,
    examples: &["heather native owned examples/owned-native/arith.hthr gcd --run --arg 12 --arg 18"],
    notes: &["The target surface for compiled Heather (`owned fn`): rows of `crates/linked/generated/OWNED.tsv` are built with this."],
};

/// `--emit asm,elf,report` (docs/infrastructure/cli-design.md §3, after
/// rustc's): what `build` writes, each kind optionally `=<path>`.
pub static EMIT: Flag = Flag {
    name: "--emit",
    aliases: &[],
    arity: Arity::Value(Kind::List, "<kind[=path],...>"),
    repeat: true,
    group: Group::Common,
    effect: Effect::Output,
    daemon: Daemon::Forward,
    help: "what to write: `elf` (the executable, the default), `asm` (the assembly, `<out>.s`), `report` (an \
           executable that prints the function's results for the `--arg` values); `elf=<path>` names a file",
};

pub static BUILD_OUT: Flag = Flag {
    name: "-o",
    aliases: &[],
    arity: Arity::Value(Kind::File, "<out>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Output,
    daemon: Daemon::Forward,
    help: "where to write: the executable, and `<out>.s` for the assembly (default: the function's name, here)",
};

/// `heather build`: `native owned` under the name the design gives the
/// everyday verb (docs/infrastructure/cli-design.md §3). The front door
/// writes the `native owned` line it stands for.
pub static BUILD: Command = Command {
    name: "build",
    section: Section::Native,
    about: "compile an `owned fn` with a kernel-checked certificate",
    positionals: &[Positional {
        name: "<file.hthr::function>",
        help: "the function, after its file (`arith.hthr::gcd`) or its module (`arith::gcd`)",
    }],
    min: 1,
    max: Some(1),
    min_unless: &[],
    flags: &[&EMIT, &BUILD_OUT, &OWNED_ARG, &SYMBOL, &OWNED_STACK, &OWNED_ARENA, &NO_CERTIFY, &NO_OPTIMIZE, &OWNED_EXPLAIN_OPTIMIZER, &SEARCH, &CACHE, &CACHE_DIR, &ACCEPT_STALE, &KERNEL_WORKERS, &USE_DAEMON, &NO_DAEMON, &SOCKET],
    subcommands: &[],
    double_dash: false,
    examples: &[
        "heather build examples/owned-native/arith.hthr::gcd",
        "heather build examples/owned-native/arith.hthr::gcd --emit asm,elf -o target/gcd",
    ],
    notes: &["`build` is `native owned` with `--emit`: `heather build f.hthr::g --emit asm,elf -o out` runs \
              `heather native owned f.hthr g --asm out.s --elf out`, said on stderr."],
};

/// `heather run`: build, then run on the arguments after `--`.
pub static RUN: Command = Command {
    name: "run",
    section: Section::Native,
    about: "compile an `owned fn` and run it on the arguments after `--`",
    positionals: &[
        Positional { name: "<file.hthr::function>", help: "the function, as `build` names it" },
        Positional { name: "[-- <arg>...]", help: "one argument per parameter, in order" },
    ],
    min: 1,
    max: None,
    min_unless: &[],
    flags: &[&OWNED_ARG, &SYMBOL, &OWNED_STACK, &OWNED_ARENA, &NO_CERTIFY, &NO_OPTIMIZE, &OWNED_EXPLAIN_OPTIMIZER, &SEARCH, &CACHE, &CACHE_DIR, &ACCEPT_STALE, &KERNEL_WORKERS, &USE_DAEMON, &NO_DAEMON, &SOCKET],
    subcommands: &[],
    double_dash: true,
    examples: &["heather run examples/owned-native/arith.hthr::gcd -- 12 18"],
    notes: &["`run` is `native owned --run`, its arguments `--arg`s."],
};

pub static LINKED_CHECK: Flag = Flag {
    name: "--check",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "write nothing; fail if a generated file is stale",
};

pub static LINKED_ROWS: Flag = Flag {
    name: "--rows",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "print the `runtime fn` rows: module, function, symbol, entries",
};

pub static LINKED_OWNED_ROWS: Flag = Flag {
    name: "--owned-rows",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "print the `owned fn` rows: module, function, symbol, and the modules `native owned` loads beside them",
};

pub static LINKED_EXPORTS: Command = Command {
    name: "exports",
    section: Section::Native,
    about: "regenerate the Rust bindings of `crates/linked` from its generated directory",
    positionals: &[Positional { name: "<generated-dir>", help: "`crates/linked/generated`; the one option comes after it" }],
    min: 1,
    max: Some(1),
    min_unless: &[],
    flags: &[&LINKED_CHECK, &LINKED_ROWS, &LINKED_OWNED_ROWS],
    subcommands: &[],
    double_dash: false,
    examples: &["heather native exports crates/linked/generated --check"],
    notes: &["`scripts/linked` drives this; see crates/linked/CLAUDE.md."],
};

pub static LIFT_OUT: Flag = Flag {
    name: "-o",
    aliases: &["--output"],
    arity: Arity::Value(Kind::File, "<output.hthr>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Output,
    daemon: Daemon::None,
    help: "the module to write (default: stdout)",
};

pub static LIFT_NAME: Flag = Flag {
    name: "--name",
    aliases: &[],
    arity: Arity::Value(Kind::Name, "<prefix>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "the prefix of the lifted declarations' names",
};

pub static LIFT_OBJ: Command = Command {
    name: "lift",
    section: Section::Object,
    about: "lift a function of an x86-64 object file into a Heather module",
    positionals: &[
        Positional { name: "<file.o>", help: "the object file" },
        Positional { name: "<symbol>", help: "the function's symbol" },
    ],
    min: 2,
    max: Some(2),
    min_unless: &[],
    flags: &[&LIFT_OUT, &LIFT_NAME],
    subcommands: &[],
    double_dash: false,
    examples: &["heather obj lift sum_bytes.o sum_bytes --name c_sum -o c_sum.hthr"],
    notes: &[],
};

pub static AUDIT_JSON: Flag = Flag {
    name: "--json",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "print the audit as JSON",
};

pub static AUDIT_TSV: Flag = Flag {
    name: "--tsv",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "print the audit as tab-separated rows",
};

pub static AUDIT_PROOFS: Flag = Flag {
    name: "--proofs",
    aliases: &[],
    arity: Arity::Value(Kind::Dir, "<dir>"),
    repeat: true,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "a directory of proofs about the objects' functions",
};

pub static AUDIT_NO_CHECK: Flag = Flag {
    name: "--no-check",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Weakens,
    daemon: Daemon::None,
    help: "lift and report without checking the lifted modules",
};

pub static AUDIT_WORK: Flag = Flag {
    name: "--work",
    aliases: &[],
    arity: Arity::Value(Kind::Dir, "<dir>"),
    repeat: false,
    group: Group::Advanced,
    effect: Effect::Location,
    daemon: Daemon::None,
    help: "where the lifted modules are written (default: a temporary directory)",
};

pub static AUDIT_CACHE_DIR: Flag = Flag {
    name: "--cache-dir",
    aliases: &[],
    arity: Arity::Value(Kind::Dir, "<dir>"),
    repeat: false,
    group: Group::Cache,
    effect: Effect::Weakens,
    daemon: Daemon::None,
    help: "the cache the checks use (default: `--cache`'s)",
};

pub static AUDIT_OBJ: Command = Command {
    name: "audit",
    section: Section::Object,
    about: "lift every function of x86-64 object files and report what is proved about each",
    positionals: &[Positional { name: "<file.o | dir>...", help: "object files, or directories of them" }],
    min: 1,
    max: None,
    min_unless: &[],
    flags: &[&AUDIT_JSON, &AUDIT_TSV, &AUDIT_PROOFS, &AUDIT_NO_CHECK, &AUDIT_WORK, &AUDIT_CACHE_DIR, &ACCEPT_STALE],
    subcommands: &[],
    double_dash: false,
    examples: &["heather obj audit sum_bytes.o --tsv"],
    notes: &[],
};

pub static PERF_PROFILE: Flag = Flag {
    name: "--cpu",
    aliases: &[],
    arity: Arity::Value(Kind::Name, "<name>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "target CPU microarchitecture profile (`zen2`, `zen3`, `zen4`, `skylake`, `icelake`, `alderlake`, `golden-cove`, `sapphire-rapids`, or `unit`; default: `zen3`)",
};

pub static PERF_PROFILE_FILE: Flag = Flag {
    name: "--profile-file",
    aliases: &[],
    arity: Arity::Value(Kind::Path, "<path.json>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "load calibrated microarchitecture profile overrides from a JSON file",
};

pub static PERF_MISP_RATE: Flag = Flag {
    name: "--misp-rate",
    aliases: &[],
    arity: Arity::Value(Kind::Count, "<pct>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "conditional branch misprediction rate percentage 0..=100 (default: 50)",
};

pub static PERF_COMPARE: Flag = Flag {
    name: "--compare",
    aliases: &[],
    arity: Arity::Value(Kind::Path, "<other.o>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "compare predicted core cost side-by-side against a symbol in another object file",
};

pub static PERF_COMPARE_SYMBOL: Flag = Flag {
    name: "--compare-symbol",
    aliases: &[],
    arity: Arity::Value(Kind::Name, "<symbol>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "symbol name in `--compare`'s object file (defaults to the first symbol)",
};

pub static PERF_BLOCKS: Flag = Flag {
    name: "--blocks",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "print per-basic-block cost and bottleneck breakdown",
};

pub static PERF_JSON: Flag = Flag {
    name: "--json",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "print predicted core metrics as JSON",
};

pub static PERF_HEATMAP: Flag = Flag {
    name: "--heatmap",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "render an instruction-level assembly performance heatmap (side-by-side when `--compare` is given)",
};

pub static PERF_HEATMAP_JSON: Flag = Flag {
    name: "--heatmap-json",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "print the instruction-level assembly heatmap as JSON (`heather.perf.heatmap.v1`)",
};

pub static PERF_HEATMAP_HTML: Flag = Flag {
    name: "--heatmap-html",
    aliases: &[],
    arity: Arity::Value(Kind::File, "<file.html>"),
    repeat: false,
    group: Group::Output,
    effect: Effect::Output,
    daemon: Daemon::None,
    help: "write a self-contained interactive HTML assembly heatmap presentation to this file",
};

pub static PERF_OBJ: Command = Command {
    name: "perf",
    section: Section::Object,
    about: "predict x86-64 core latency, port pressure, and loop-branch costs for object code",
    positionals: &[
        Positional { name: "<file.o>", help: "the ELF64 x86-64 object file" },
        Positional { name: "[<symbol>]", help: "a function symbol (default: every function in the object)" },
    ],
    min: 1,
    max: Some(2),
    min_unless: &[],
    flags: &[&PERF_PROFILE, &PERF_PROFILE_FILE, &PERF_MISP_RATE, &PERF_COMPARE, &PERF_COMPARE_SYMBOL, &PERF_BLOCKS, &PERF_JSON, &PERF_HEATMAP, &PERF_HEATMAP_JSON, &PERF_HEATMAP_HTML],
    subcommands: &[],
    double_dash: false,
    examples: &[
        "heather obj perf sparse_has.o sparse_has",
        "heather obj perf eytzinger_lower_bound.o --cpu zen3 --compare gcc_eytz.o",
        "heather obj perf eytzinger_lower_bound.o eytzinger_lower_bound --heatmap --heatmap-html eytz.html",
    ],
    notes: &[],
};

pub static PERF_FIT_OUT: Flag = Flag {
    name: "--out",
    aliases: &["-o"],
    arity: Arity::Value(Kind::File, "<path.json>"),
    repeat: false,
    group: Group::Output,
    effect: Effect::Output,
    daemon: Daemon::None,
    help: "write the calibrated microarchitecture profile JSON to this path",
};

pub static PERF_FIT_BURSTS: Flag = Flag {
    name: "--bursts",
    aliases: &[],
    arity: Arity::Value(Kind::Count, "<n>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Resources,
    daemon: Daemon::None,
    help: "number of short bursts per microbenchmark probe, 5..=200 (default: 40)",
};

pub static PERF_FIT_QUICK: Flag = Flag {
    name: "--quick",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Resources,
    daemon: Daemon::None,
    help: "use shorter per-burst iteration counts for fast smoke calibration",
};

pub static PERF_FIT: Command = Command {
    name: "fit",
    section: Section::Object,
    about: "calibrate an x86-64 microarchitecture profile on the local CPU using noise-resistant p5 burst probes",
    positionals: &[],
    min: 0,
    max: Some(0),
    min_unless: &[],
    flags: &[&PERF_PROFILE, &PERF_PROFILE_FILE, &PERF_FIT_OUT, &PERF_FIT_BURSTS, &PERF_FIT_QUICK, &PERF_JSON],
    subcommands: &[],
    double_dash: false,
    examples: &[
        "heather obj fit --cpu zen3 --out host_zen3.json",
        "heather obj fit --quick --bursts 12 --json",
    ],
    notes: &[
        "Measures instruction latency chains, store-to-load forwarding, L1/L2/L3/DRAM pointer-chasing, and differential branch-mispredict cost via `perf_event_open` (falling back to `RDPRU` / `RDTSCP`).",
    ],
};

pub static PERF_SIM_WORKLOAD: Flag = Flag {
    name: "--workload",
    aliases: &[],
    arity: Arity::Value(Kind::Text, "<spec>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "workload driver (`auto`, `eytzinger:<N>`, `eytzinger-sweep`, `stree:<N>`, `stree-sweep`, `sparse:<CAP>`, `uf:<N>`, `swiss:<CAP>`, `swiss-miss:<CAP>`, `rh:<CAP>`, `rh-miss:<CAP>`, or `scan:<LEN>`)",
};

pub static PERF_SIM_QUERIES: Flag = Flag {
    name: "--queries",
    aliases: &[],
    arity: Arity::Value(Kind::Count, "<n>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Resources,
    daemon: Daemon::None,
    help: "number of measured workload calls to simulate and validate (default: 1024)",
};

pub static PERF_SIM_VALIDATE: Flag = Flag {
    name: "--validate",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Action,
    daemon: Daemon::None,
    help: "link and run the exact same workload on local hardware via `perf_event_open` and compare multi-counter residuals",
};

pub static PERF_SIM_FIT_OUT: Flag = Flag {
    name: "--fit-out",
    aliases: &[],
    arity: Arity::Value(Kind::File, "<path.json>"),
    repeat: false,
    group: Group::Output,
    effect: Effect::Output,
    daemon: Daemon::None,
    help: "fit dynamic M_full(theta) parameters against measured multi-counter hardware residuals (implies `--validate`) and write JSON",
};

pub static PERF_SIM_HOTSPOTS: Flag = Flag {
    name: "--hotspots",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "print the top dynamic per-PC cycle, cache-miss, and branch-miss hotspots",
};

pub static PERF_SIM: Command = Command {
    name: "sim",
    section: Section::Object,
    about: "simulate full OoO + cache + MSHR + branch-predictor execution (`M_full`) on x86-64 object code, with optional hardware validation and fitting",
    positionals: &[
        Positional { name: "<file.o>", help: "the ELF64 x86-64 object file" },
        Positional { name: "[<symbol>]", help: "a function symbol (default: first function in the object)" },
    ],
    min: 1,
    max: Some(2),
    min_unless: &[],
    flags: &[
        &PERF_SIM_WORKLOAD, &PERF_SIM_QUERIES, &PERF_PROFILE, &PERF_PROFILE_FILE,
        &PERF_COMPARE, &PERF_COMPARE_SYMBOL, &PERF_SIM_VALIDATE, &PERF_SIM_FIT_OUT,
        &PERF_SIM_HOTSPOTS, &PERF_JSON,
    ],
    subcommands: &[],
    double_dash: false,
    examples: &[
        "heather obj sim eytzinger_lower_bound.o eytzinger_lower_bound --workload eytzinger-sweep --compare gcc_ref.o --validate",
        "heather obj sim sparse_has.o sparse_has --workload sparse:1024 --hotspots",
    ],
    notes: &[
        "Simulates ROB window, per-port reservations, PSF/STLF/4K-aliasing, L1D/L2/L3 LRU caches, MSHRs (MLP), dTLB, stride prefetcher, and tournament branch prediction with speculative dispatch.",
    ],
};

pub static SUPEROPT_EXPR: Flag = Flag {
    name: "--expr",
    aliases: &[],
    arity: Arity::Value(Kind::Text, "<expr>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "target bitvector expression over x, y, z (e.g. `x * 9`, `(x & (y - 1)) < y`)",
};

pub static SUPEROPT_PRESET: Flag = Flag {
    name: "--preset",
    aliases: &[],
    arity: Arity::Value(Kind::Text, "<name>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "run a built-in superoptimizer preset (use `--list-presets` to see all)",
};

pub static SUPEROPT_LIST_PRESETS: Flag = Flag {
    name: "--list-presets",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "list built-in exact and abductive superoptimizer presets",
};

pub static SUPEROPT_WIDTH: Flag = Flag {
    name: "--width",
    aliases: &[],
    arity: Arity::Value(Kind::Count, "<bits>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Selects,
    daemon: Daemon::None,
    help: "bitvector width (`8`, `16`, `32`, or `64`; default `64`)",
};

pub static SUPEROPT_MAX_LEN: Flag = Flag {
    name: "--max-len",
    aliases: &[],
    arity: Arity::Value(Kind::Count, "<ops>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Selects,
    daemon: Daemon::None,
    help: "maximum candidate operation count in CEGIS enumeration (`1..=4`; default `3`)",
};

pub static SUPEROPT_ABDUCE: Flag = Flag {
    name: "--abduce",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Selects,
    daemon: Daemon::None,
    help: "when no cheaper unconditional rewrite exists, abduce the weakest precondition P unlocking a cheaper rewrite",
};

pub static SUPEROPT_EMIT: Flag = Flag {
    name: "--emit",
    aliases: &[],
    arity: Arity::Value(Kind::File, "<out.hthr>"),
    repeat: false,
    group: Group::Output,
    effect: Effect::Output,
    daemon: Daemon::None,
    help: "write the synthesized zero-axiom `by bv_decide()` Heather theorem to a file",
};

pub static SUPEROPT_VERIFY: Flag = Flag {
    name: "--verify",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Selects,
    daemon: Daemon::None,
    help: "kernel-check the synthesized rewrite with `heather check --deny-axioms` (`by bv_decide()`)",
};

pub static PERF_SUPEROPT: Command = Command {
    name: "superopt",
    section: Section::Object,
    about: "abductive `bv_decide` bitvector superoptimizer scored under `M_core(cpu)` with zero-axiom Heather certificate emission",
    positionals: &[
        Positional { name: "[<expr>]", help: "optional positional target expression (or pass `--expr` / `--preset`)" },
    ],
    min: 0,
    max: Some(1),
    min_unless: &[],
    flags: &[
        &SUPEROPT_EXPR, &SUPEROPT_PRESET, &SUPEROPT_LIST_PRESETS, &SUPEROPT_WIDTH,
        &SUPEROPT_MAX_LEN, &SUPEROPT_ABDUCE, &PERF_PROFILE, &SUPEROPT_EMIT,
        &SUPEROPT_VERIFY, &CACHE_DIR, &PERF_JSON,
    ],
    subcommands: &[],
    double_dash: false,
    examples: &[
        "heather obj superopt --preset mul_pow2_add --verify",
        "heather obj superopt --preset abduce_and_lt --abduce --verify",
        "heather obj superopt --expr '(x >> 3) << 3' --cpu zen3 --verify",
    ],
    notes: &[
        "Enumerates observational-equivalence classes up to `--max-len` ops, ranks strictly cheaper rewrites under `M_core(cpu)`, optionally abduces weakest preconditions, and emits standalone zero-axiom `by bv_decide()` theorems.",
    ],
};

pub static MINE_FN: Flag = Flag {
    name: "--fn",
    aliases: &[],
    arity: Arity::Value(Kind::Name, "<name>"),
    repeat: true,
    group: Group::Common,
    effect: Effect::Selects,
    daemon: Daemon::None,
    help: "when mining `.hthr` sources, restrict to the named `owned fn` (repeatable)",
};

pub static MINE_BUDGET: Flag = Flag {
    name: "--budget",
    aliases: &[],
    arity: Arity::Value(Kind::Count, "<n>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Resources,
    daemon: Daemon::None,
    help: "maximum hot algebraic/range candidates fed to `superopt` (default `8`)",
};

pub static MINE_RULES_FILE: Flag = Flag {
    name: "--rules",
    aliases: &[],
    arity: Arity::Value(Kind::File, "<file.hthr>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "existing rule library for subsumption filtering (default: `lib/native/function_ir/function_ir_rules.hthr`)",
};

pub static MINE_TOP: Flag = Flag {
    name: "--top",
    aliases: &[],
    arity: Arity::Value(Kind::Count, "<n>"),
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "maximum ranked rows printed per diagnostic bucket (default `10`)",
};

pub static PERF_MINE_RULES: Command = Command {
    name: "mine-rules",
    section: Section::Object,
    about: "corpus-wide `--explain-optimizer=json` -> `superopt` blocker aggregator and zero-axiom rule miner",
    positionals: &[
        Positional { name: "<input>...", help: "one or more `--explain-optimizer=json` files (or `-` for stdin) and/or `.hthr` source files" },
    ],
    min: 1,
    max: None,
    min_unless: &[],
    flags: &[
        &MINE_FN, &MINE_BUDGET, &SUPEROPT_MAX_LEN, &SUPEROPT_WIDTH,
        &PERF_PROFILE, &MINE_RULES_FILE, &SUPEROPT_VERIFY, &CACHE_DIR,
        &MINE_TOP, &PERF_JSON,
    ],
    subcommands: &[],
    double_dash: false,
    examples: &[
        "heather obj mine-rules explain_a.json explain_b.json --budget 8",
        "heather obj mine-rules explain.json --budget 4 --verify --json",
        "heather obj mine-rules lib/native/data/robin_hood_native.hthr --fn rh_get_or",
    ],
    notes: &[
        "Aggregates, alpha-normalizes, and deduplicates `blocked_opportunities` across routines into three buckets: missing algebraic/range rules (synthesized via `superopt` and filtered against `function_ir_rules.hthr`), missing loop-carried invariants, and missing caller preconditions (`Required`).",
    ],
};

pub static K0_SEARCH: Flag = Flag {
    name: "-L",
    aliases: &[],
    arity: Arity::Value(Kind::Dir, "<dir>"),
    repeat: true,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "add a directory to the module search path",
};

pub static K0_OUT: Flag = Flag {
    name: "-o",
    aliases: &["--output"],
    arity: Arity::Value(Kind::File, "<file.k0|.k0b>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Output,
    daemon: Daemon::None,
    help: "the certificate to write",
};

pub static K0_BIN: Flag = Flag {
    name: "--bin",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Output,
    effect: Effect::Output,
    daemon: Daemon::None,
    help: "write the binary form (`.k0b`)",
};

pub static K0_EMIT_5: Flag = Flag {
    name: "--emit-k0-5",
    aliases: &[],
    arity: Arity::Value(Kind::File, "<elf>"),
    repeat: false,
    group: Group::Output,
    effect: Effect::Output,
    daemon: Daemon::None,
    help: "also write the K0.5 checker for the certificate as an executable",
};

pub static K0_ROOT: Flag = Flag {
    name: "--root",
    aliases: &[],
    arity: Arity::Value(Kind::Name, "<decl>"),
    repeat: true,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "export only what this declaration needs (default: everything loaded)",
};

pub static K0_CHECK: Flag = Flag {
    name: "--check",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Action,
    daemon: Daemon::None,
    help: "check the exported certificate with the core kernel",
};

pub static K0_STRICT: Flag = Flag {
    name: "--strict",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Selects,
    daemon: Daemon::None,
    help: "refuse rather than skip what the core kernel cannot state",
};

pub static K0_FUEL: Flag = Flag {
    name: "--fuel",
    aliases: &[],
    arity: Arity::Value(Kind::Int, "<n>"),
    repeat: false,
    group: Group::Advanced,
    effect: Effect::Resources,
    daemon: Daemon::None,
    help: "the core kernel's fuel for `--check`",
};

pub static K0_MAX_LEVEL: Flag = Flag {
    name: "--max-level",
    aliases: &[],
    arity: Arity::Value(Kind::Int, "<n>"),
    repeat: false,
    group: Group::Advanced,
    effect: Effect::Selects,
    daemon: Daemon::None,
    help: "the highest universe level the export may use",
};

pub static K0_ALLOW_REFUSED: Flag = Flag {
    name: "--allow-refused",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Advanced,
    effect: Effect::Weakens,
    daemon: Daemon::None,
    help: "write the certificate even when some declarations were refused",
};

pub static K0_CACHE: Flag = Flag {
    name: "--cache",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Cache,
    effect: Effect::Weakens,
    daemon: Daemon::None,
    help: "use the content-addressed cache while loading",
};

pub static K0_CACHE_DIR: Flag = Flag {
    name: "--cache-dir",
    aliases: &[],
    arity: Arity::Value(Kind::Dir, "<dir>"),
    repeat: false,
    group: Group::Cache,
    effect: Effect::Weakens,
    daemon: Daemon::None,
    help: "the cache's directory; implies `--cache`",
};

pub static EXPORT_K0: Command = Command {
    name: "k0",
    section: Section::Export,
    about: "export checked declarations as a certificate for the minimal core kernel (K0)",
    positionals: &[Positional { name: "<path>...", help: "files or directories, as for `check`" }],
    min: 1,
    max: None,
    min_unless: &[],
    flags: &[&K0_OUT, &K0_BIN, &K0_EMIT_5, &K0_ROOT, &K0_CHECK, &K0_STRICT, &K0_FUEL, &K0_MAX_LEVEL, &K0_ALLOW_REFUSED, &K0_SEARCH, &K0_CACHE, &K0_CACHE_DIR],
    subcommands: &[],
    double_dash: false,
    examples: &["heather export k0 lib/std/data/list.hthr -o list.k0 --check"],
    notes: &[],
};

pub static WEB_OUT: Flag = Flag {
    name: "-o",
    aliases: &[],
    arity: Arity::Value(Kind::Dir, "<out-dir>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Output,
    daemon: Daemon::None,
    help: "the directory to write the bundle into",
};

pub static WEB_BUNDLE: Command = Command {
    name: "web",
    section: Section::Export,
    about: "write the modules and images the web editor loads",
    positionals: &[Positional { name: "<file-or-dir>...", help: "the roots of the bundle" }],
    min: 1,
    max: None,
    min_unless: &[],
    flags: &[&WEB_OUT, &SEARCH, &CACHE, &CACHE_DIR, &ACCEPT_STALE_CHECK, &KERNEL_WORKERS],
    subcommands: &[],
    double_dash: false,
    examples: &["heather export web --cache-dir target/decl-cache -o web/bundle lib/std"],
    notes: &["`scripts/web-build` drives this (docs/infrastructure/web-build-design.md)."],
};

pub static SAT: Command = Command {
    name: "sat",
    section: Section::Service,
    about: "decide a DIMACS CNF formula, printing an LRAT refutation or a model",
    positionals: &[Positional { name: "<file.cnf>", help: "the formula" }],
    min: 1,
    max: Some(1),
    min_unless: &[],
    flags: &[],
    subcommands: &[],
    double_dash: false,
    examples: &["heather dev sat formula.cnf"],
    notes: &["Exit codes, as SAT solvers use them: 10 satisfiable, 20 unsatisfiable (the refutation follows `s UNSATISFIABLE`)."],
};

macro_rules! probe_flag {
    ($id:ident, $name:literal, $kind:expr, $ph:literal, $help:literal) => {
        pub static $id: Flag = Flag {
            name: $name,
            aliases: &[],
            arity: Arity::Value($kind, $ph),
            repeat: false,
            group: Group::Common,
            effect: Effect::Input,
            daemon: Daemon::None,
            help: $help,
        };
    };
}

probe_flag!(PROBE_MIN_LINES, "--min-lines", Kind::Count, "<n>", "probe only proofs at least this many lines long");
probe_flag!(PROBE_MAX_DEPTH, "--max-depth", Kind::Count, "<n>", "how deep into a proof to look for replaceable steps");
probe_flag!(PROBE_TIMEOUT, "--timeout-ms", Kind::Count, "<ms>", "the time a candidate tactic may take");
probe_flag!(PROBE_MAX_REQUESTS, "--max-requests", Kind::Count, "<n>", "the most candidate checks to make");
probe_flag!(PROBE_MAX_SLOWDOWN, "--max-slowdown", Kind::Text, "<x>", "the most a replacement may slow the declaration down, as a factor");
probe_flag!(PROBE_LADDER, "--ladder", Kind::List, "<t1,t2,...>", "the tactics to try, in order");
probe_flag!(PROBE_ONLY, "--only", Kind::List, "<decl>[,<decl>...]", "probe only these declarations");
probe_flag!(PROBE_JSON, "--json", Kind::File, "<file>", "write the findings as JSON to this file");
probe_flag!(PROBE_APPLY_MIN_SAVED, "--apply-min-saved", Kind::Count, "<n>", "with `--apply`, the fewest lines a replacement must save");
probe_flag!(PROBE_APPLY_MAX_MS, "--apply-max-ms", Kind::Count, "<ms>", "with `--apply`, the slowest a replacement may be");
probe_flag!(PROBE_MAX_CLUSTERS, "--max-clusters", Kind::Count, "<n>", "the most clusters of findings to print");
probe_flag!(PROBE_SAMPLES, "--samples", Kind::Count, "<n>", "examples printed per cluster");

pub static PROBE_NO_EXTRA: Flag = Flag {
    name: "--no-extra-tactics",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "try only the ladder's tactics",
};

pub static PROBE_APPLY: Flag = Flag {
    name: "--apply",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Action,
    daemon: Daemon::None,
    help: "rewrite the sources with the replacements found",
};

pub static PROBE_VERBOSE: Flag = Flag {
    name: "--verbose",
    aliases: &["-v"],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "say more about each candidate",
};

pub static PROBE_SEARCH: Flag = Flag {
    name: "-L",
    aliases: &[],
    arity: Arity::Value(Kind::Dir, "<dir>"),
    repeat: true,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "add a directory to the module search path",
};

pub static PROBE: Command = Command {
    name: "probe",
    section: Section::Service,
    about: "look for proof steps a stock tactic could replace, and optionally replace them",
    positionals: &[Positional { name: "<file-or-dir>...", help: "the modules to probe" }],
    min: 1,
    max: None,
    min_unless: &[],
    flags: &[
        &PROBE_MIN_LINES, &PROBE_MAX_DEPTH, &PROBE_TIMEOUT, &PROBE_MAX_REQUESTS, &PROBE_MAX_SLOWDOWN, &PROBE_LADDER,
        &PROBE_ONLY, &PROBE_NO_EXTRA, &PROBE_JSON, &PROBE_APPLY, &PROBE_APPLY_MIN_SAVED, &PROBE_APPLY_MAX_MS,
        &PROBE_MAX_CLUSTERS, &PROBE_SAMPLES, &PROBE_VERBOSE, &PROBE_SEARCH, &K0_CACHE, &K0_CACHE_DIR, &ACCEPT_STALE,
    ],
    subcommands: &[],
    double_dash: false,
    examples: &["heather dev probe --cache --only List::len_append lib/std/data/list.hthr"],
    notes: &[],
};

pub static IDLE_SECS: Flag = Flag {
    name: "--idle-secs",
    aliases: &[],
    arity: Arity::Value(Kind::Int, "<n>"),
    repeat: false,
    group: Group::Daemon,
    effect: Effect::Resources,
    daemon: Daemon::None,
    help: "exit after this many seconds without a request",
};

pub static QUIET: Flag = Flag {
    name: "--quiet",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Daemon,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "if a daemon is already running there, exit 0 silently",
};

pub static DAEMON_SOCKET: Flag = Flag {
    name: "--socket",
    aliases: &[],
    arity: Arity::Value(Kind::Path, "<path>"),
    repeat: false,
    group: Group::Daemon,
    effect: Effect::Location,
    daemon: Daemon::None,
    help: "the daemon's socket (default: HEATHER_DAEMON_SOCKET, else the per-user default)",
};

pub static DAEMON_STATUS: Command = Command {
    name: "status",
    section: Section::Service,
    about: "say whether a daemon is running, and what it holds",
    positionals: &[],
    min: 0,
    max: Some(0),
    min_unless: &[],
    flags: &[&DAEMON_SOCKET],
    subcommands: &[],
    double_dash: false,
    examples: &["heather daemon status"],
    notes: &[],
};

pub static DAEMON_STOP: Command = Command {
    name: "stop",
    section: Section::Service,
    about: "stop a running daemon",
    positionals: &[],
    min: 0,
    max: Some(0),
    min_unless: &[],
    flags: &[&DAEMON_SOCKET],
    subcommands: &[],
    double_dash: false,
    examples: &["heather daemon stop"],
    notes: &[],
};

pub static DAEMON: Command = Command {
    name: "daemon",
    section: Section::Service,
    about: "serve checks from a resident process that keeps the prelude, caches and worlds warm",
    positionals: &[],
    min: 0,
    max: Some(0),
    min_unless: &[],
    flags: &[&DAEMON_SOCKET, &IDLE_SECS, &QUIET],
    subcommands: &[&DAEMON_STATUS, &DAEMON_STOP],
    double_dash: false,
    examples: &["heather daemon --idle-secs 600", "heather daemon status"],
    notes: &[
        "`check`, `eval`, and the native commands use a running daemon unless a run names a process-scoped \
         option or variable (`heather help env`), `--no-daemon`, or HEATHER_NO_DAEMON=1.",
    ],
};

/// Every command, in overview order.
pub static EXPLAIN: Command = Command {
    name: "explain",
    section: Section::Check,
    about: "what a diagnostic code means, and what usually fixes it",
    positionals: &[Positional {
        name: "[<code>]",
        help: "a code as diagnostics print it (`conv/mismatch`), or a family (`tactic`); none lists every code",
    }],
    min: 0,
    max: Some(1),
    min_unless: &[],
    flags: &[],
    subcommands: &[],
    double_dash: false,
    examples: &["heather explain conv/mismatch", "heather explain tactic", "heather explain"],
    notes: &["The pages are `docs/diagnostics/<family>/<name>.md`, compiled in; a code without a page of its own prints its family's."],
};

pub static ENV_JSON: Flag = Flag {
    name: "--json",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "print the table as JSON (`schema`, then a row per setting)",
};

pub static ENV_COMMAND: Command = Command {
    name: "env",
    section: Section::Service,
    about: "the settings a run here would take, and where each comes from",
    positionals: &[],
    min: 0,
    max: Some(0),
    min_unless: &[],
    flags: &[&ENV_JSON],
    subcommands: &[],
    double_dash: false,
    examples: &["heather env", "heather env --json", "heather -Z lexer=linked env"],
    notes: &[
        "Each row is a setting, its value, and its source: a flag, a variable, the workspace's \
         `.heather/config.toml` (found by walking up from the working directory), the user's \
         `~/.heather/config.toml`, or the built-in default. `-Z` switches and traces in effect are rows too.",
    ],
};

pub static SHOW_FORMAT: Flag = Flag {
    name: "--format",
    aliases: &[],
    arity: Arity::Value(Kind::Text, "<human|short|json>"),
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "how to print the record: `human` (the default: each diagnostic in full), `short` (a line \
           each) or `json` (the recorded events, as `check --format json` printed them)",
};

pub static SHOW_JSON: Flag = Flag {
    name: "--json",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "the same as `--format json`",
};

pub static SHOW_TOP: Flag = Flag {
    name: "--top",
    aliases: &[],
    arity: Arity::Value(Kind::Count, "<n>"),
    repeat: false,
    group: Group::Output,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "with `#timings`: how many declarations (20 by default)",
};

pub static SHOW: Command = Command {
    name: "show",
    section: Section::Check,
    about: "print a recorded run again, in full: its diagnostics, its goals, its timings",
    positionals: &[Positional {
        name: "[<run:ref>|runs]",
        help: "`run:last`, `run:-2`, `run:r-7f3a` (an id or its prefix), with `#d3` for one diagnostic, \
               `#goals` for every open goal, or `#timings` for the slowest declarations of the `--timings` \
               table the run wrote (and those still running if it was stopped), or `#cache` for each module it \
               replayed from a stale image (a run prints one line for them); `runs` lists the records. \
               None is `run:last`",
    }],
    min: 0,
    max: Some(1),
    min_unless: &[],
    flags: &[&SHOW_FORMAT, &SHOW_JSON, &SHOW_TOP, &SHOW_ALL_WARNINGS],
    subcommands: &[],
    double_dash: false,
    examples: &[
        "heather show run:last",
        "heather show run:last#d3",
        "heather show run:last#goals",
        "heather show run:-2 --format json",
        "heather show run:last#timings --top 10",
        "heather show runs",
    ],
    notes: &[
        "Every `check` run inside a workspace keeps its whole event stream under \
         `target/heather/runs/<id>/`, whatever its `--format` and `--max-output` printed; the newest 20 are \
         kept (`[runs] keep` in `.heather/config.toml`, `HEATHER_RUNS=off`). Nothing is checked again.",
        "`heather check @failed` checks again what the last `check` refused.",
    ],
};

pub static NEW_NAME: Flag = Flag {
    name: "--name",
    aliases: &[],
    arity: Arity::Value(Kind::Name, "<name>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "package name in `heather.toml` (defaults to the directory name)",
};

pub static TMPL_BIN: Flag = Flag {
    name: "--bin",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "create an executable starter (`src/main.hthr`, required `[targets.main]`)",
};

pub static TMPL_MATH: Flag = Flag {
    name: "--math",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "create a pure proof/math starter (`src/<name>.hthr`, no `[targets]`)",
};

pub static TMPL_LIB: Flag = Flag {
    name: "--lib",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "create a package-root library starter (`src/<name>.hthr` + `src/<name>/helpers.hthr`)",
};

pub static TMPL_DROPIN: Flag = Flag {
    name: "--dropin",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Input,
    daemon: Daemon::None,
    help: "create a System V `.s` drop-in export starter (`kind = \"asm\"` + spec theorem)",
};

pub static NEW: Command = Command {
    name: "new",
    section: Section::Check,
    about: "create a new standalone Heather project with `heather.toml` and starter code",
    positionals: &[Positional {
        name: "<dir>",
        help: "the directory to create (must not already be non-empty)",
    }],
    min: 1,
    max: Some(1),
    min_unless: &[],
    flags: &[&NEW_NAME, &TMPL_BIN, &TMPL_MATH, &TMPL_LIB, &TMPL_DROPIN],
    subcommands: &[],
    double_dash: false,
    examples: &[
        "heather new hello",
        "heather new my-proofs --math",
        "heather new crc-dropin --dropin",
    ],
    notes: &[
        "With no template flag, creates a hybrid starter (`src/main.hthr` with a small `owned fn main` and a theorem, and `[targets.main]` marked `optional = true` so deleting `main` keeps `heather check` working).",
    ],
};

pub static INIT: Command = Command {
    name: "init",
    section: Section::Check,
    about: "initialize a `heather.toml` project manifest in an existing directory",
    positionals: &[Positional {
        name: "[<dir>]",
        help: "the directory to initialize (default: `.`)",
    }],
    min: 0,
    max: Some(1),
    min_unless: &[],
    flags: &[&NEW_NAME, &TMPL_BIN, &TMPL_MATH, &TMPL_LIB, &TMPL_DROPIN],
    subcommands: &[],
    double_dash: false,
    examples: &["heather init", "heather init --math"],
    notes: &["Never overwrites existing `.hthr` files or an existing `heather.toml`."],
};

pub static VERIFY: Command = Command {
    name: "verify",
    section: Section::Check,
    about: "check targets directly against this build's kernel with no cache",
    positionals: &[Positional {
        name: "[<target>...]",
        help: "targets as for `check` (optional inside a `heather.toml` project: defaults to `src/`)",
    }],
    min: 1,
    max: None,
    min_unless: &["-e"],
    flags: &[
        &SEARCH, &DENY_AXIOMS, &REVIEW, &EXPECTATIONS, &MEANING_CHECK,
        &TIMINGS, &FORMAT, &CHECK_JSON, &MAX_OUTPUT, &KERNEL_WORKERS,
        &USE_DAEMON, &NO_DAEMON, &SOCKET, &SOURCE, &IMPORT, &ALL_WARNINGS,
    ],
    subcommands: &[],
    double_dash: false,
    examples: &[
        "heather verify lib/std/data/list.hthr",
        "heather verify --deny-axioms lib/std/data/list.hthr",
    ],
    notes: &[
        "`verify` is `check --no-cache`. It allows axioms unless `--deny-axioms` is passed; both `check` and `verify` report axiom usage in their output.",
    ],
};

pub static CACHE_MAX_AGE_DAYS: Flag = Flag {
    name: "--max-age-days",
    aliases: &[],
    arity: Arity::Value(Kind::Count, "<days>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Action,
    daemon: Daemon::None,
    help: "remove cache entries older than this many days (default: 30)",
};

pub static CACHE_MAX_SIZE: Flag = Flag {
    name: "--max-size",
    aliases: &[],
    arity: Arity::Value(Kind::Count, "<size>"),
    repeat: false,
    group: Group::Common,
    effect: Effect::Action,
    daemon: Daemon::None,
    help: "after age pruning, evict oldest unpinned entries until total size is at most <size> (e.g. 500MiB, 2GiB)",
};

pub static CACHE_DRY_RUN: Flag = Flag {
    name: "--dry-run",
    aliases: &[],
    arity: Arity::Switch,
    repeat: false,
    group: Group::Common,
    effect: Effect::Presentation,
    daemon: Daemon::None,
    help: "report what would be removed without deleting anything",
};

pub static CACHE_STATUS: Command = Command {
    name: "status",
    section: Section::Service,
    about: "show the unified cache location, read-only toolchain cache, and disk usage",
    positionals: &[],
    min: 0,
    max: Some(0),
    min_unless: &[],
    flags: &[&JSON],
    subcommands: &[],
    double_dash: false,
    examples: &["heather cache status", "heather cache status --json"],
    notes: &[],
};

pub static CACHE_PRUNE: Command = Command {
    name: "prune",
    section: Section::Service,
    about: "remove stale unpinned entries from the writable cache directory",
    positionals: &[],
    min: 0,
    max: Some(0),
    min_unless: &[],
    flags: &[&CACHE_MAX_AGE_DAYS, &CACHE_MAX_SIZE, &CACHE_DRY_RUN],
    subcommands: &[],
    double_dash: false,
    examples: &["heather cache prune --dry-run", "heather cache prune --max-age-days 7", "heather cache prune --max-size 1GiB"],
    notes: &["Never touches `.latest`/`.src` pointers or the read-only toolchain cache."],
};

pub static CACHE_CMD: Command = group(
    "cache",
    Section::Service,
    "inspect and prune the unified cross-version cache",
    &[&CACHE_STATUS, &CACHE_PRUNE],
    &["heather cache status", "heather cache prune --dry-run"],
);

pub static TEST_CMD: Command = Command {
    name: "test",
    section: Section::Check,
    about: "check test files with `--expectations` (defaults to `tests/` inside a project)",
    positionals: &[Positional {
        name: "[<target>...]",
        help: "files or directories to check (optional inside a `heather.toml` project: defaults to `tests/`)",
    }],
    min: 0,
    max: None,
    min_unless: &[],
    flags: &[
        &SEARCH, &CACHE, &NO_CACHE, &CACHE_DIR, &ACCEPT_STALE_CHECK,
        &DENY_AXIOMS, &REVIEW, &FORMAT, &CHECK_JSON, &MAX_OUTPUT,
        &KERNEL_WORKERS, &USE_DAEMON, &NO_DAEMON, &SOCKET, &ALL_WARNINGS,
    ],
    subcommands: &[],
    double_dash: false,
    examples: &["heather test lib/_tests", "heather test --deny-axioms lib/_tests"],
    notes: &[
        "`test` is `check --expectations`. Inside a `heather.toml` project with no arguments it checks `[paths] tests` (default `tests/`).",
    ],
};

pub static COMMANDS: &[&Command] = &[
    &NEW, &INIT, &CHECK, &VERIFY, &TEST_CMD, &GOALS, &FIX_COMMAND, &WATCH, &EVAL, &FMT, &OBLIGATIONS, &AXIOMS, &EXPLAIN_IMPORT, &EXPLAIN, &SHOW, &ENV_COMMAND,
    &BUILD, &RUN, &NATIVE,
    &OBJ,
    &EXPORT,
    &DAEMON, &CACHE_CMD, &DEV, &X,
];

/// A group (docs/infrastructure/cli-design.md §3): a word whose
/// subcommands are the commands, and which takes nothing of its own.
const fn group(name: &'static str, section: Section, about: &'static str, subcommands: &'static [&'static Command], examples: &'static [&'static str]) -> Command {
    Command {
        name,
        section,
        about,
        positionals: &[],
        min: 0,
        max: Some(0),
        min_unless: &[],
        flags: &[],
        subcommands,
        double_dash: false,
        examples,
        notes: &[],
    }
}

pub static NATIVE: Command = group(
    "native",
    Section::Native,
    "compile Heather to native code, and the tools beside it",
    &[&COMPILE_OWNED, &COMPILE_X86, &WRITE_ELF, &REFLECT, &WARM_NATIVE, &LINKED_EXPORTS],
    &["heather native owned examples/owned-native/arith.hthr gcd --run --arg 12 --arg 18"],
);

pub static OBJ: Command = group(
    "obj",
    Section::Object,
    "lift, audit, model, calibrate, simulate, superoptimize, and mine rules from x86-64 object code",
    &[&LIFT_OBJ, &AUDIT_OBJ, &PERF_OBJ, &PERF_FIT, &PERF_SIM, &PERF_SUPEROPT, &PERF_MINE_RULES],
    &["heather obj audit sum_bytes.o --tsv", "heather obj perf sparse_has.o sparse_has", "heather obj fit --cpu zen3 --out host_zen3.json", "heather obj sim sparse_has.o --workload sparse:1024", "heather obj superopt --preset mul_pow2_add --verify", "heather obj mine-rules explain.json --budget 8"],
);

pub static EXPORT: Command = group(
    "export",
    Section::Export,
    "write checked declarations out for another checker or the web editor",
    &[&EXPORT_K0, &WEB_BUNDLE],
    &["heather export k0 lib/std/data/list.hthr -o list.k0 --check"],
);

pub static DEV: Command = group(
    "dev",
    Section::Service,
    "tools for working on Heather itself",
    &[&PROBE, &SAT],
    &["heather dev sat formula.cnf"],
);

/// `heather x`: read by the front door itself, since the words after the
/// task are the task's; declared for `help` and `help --json`.
pub static X: Command = Command {
    name: "x",
    section: Section::Service,
    about: "run a task of this workspace (`.heather/config.toml` `[x]`): `heather x test`",
    positionals: &[
        Positional { name: "[<task>]", help: "the task; none lists them" },
        Positional { name: "[<arg>...]", help: "the task's own arguments, passed on as they are" },
    ],
    min: 0,
    max: None,
    min_unless: &[],
    flags: &[],
    subcommands: &[],
    double_dash: false,
    examples: &["heather x", "heather x test --fast -p heather-cli"],
    notes: &["A task runs in the directory it was asked from, without `heather`'s own limits: \
              the task sets its own (`scripts/test` does)."],
};

/// The commands the tree renamed (docs/infrastructure/cli-design.md §3,
/// §11.3): each old name and the path it has now. An old name keeps
/// working, with a note, and stays the name the binary dispatches on, so
/// the daemon's protocol and every caller of `main`'s dispatch are
/// unchanged.
pub static RENAMED: &[(&str, &[&str])] = &[
    ("compile-owned", &["native", "owned"]),
    ("compile-x86", &["native", "x86"]),
    ("write-elf", &["native", "elf"]),
    ("reflect", &["native", "reflect"]),
    ("warm-native", &["native", "warm"]),
    ("linked-exports", &["native", "exports"]),
    ("lift-obj", &["obj", "lift"]),
    ("audit-obj", &["obj", "audit"]),
    ("perf-obj", &["obj", "perf"]),
    ("perf-fit", &["obj", "fit"]),
    ("sim-obj", &["obj", "sim"]),
    ("superopt-obj", &["obj", "superopt"]),
    ("mine-rules-obj", &["obj", "mine-rules"]),
    ("export-k0", &["export", "k0"]),
    ("web-bundle", &["export", "web"]),
    ("probe", &["dev", "probe"]),
    ("sat", &["dev", "sat"]),
];

/// A top-level command by name.
pub fn command(name: &str) -> Option<&'static Command> {
    COMMANDS.iter().copied().find(|c| c.name == name)
}

/// The commands a path of words names (`["native", "x86"]`).
pub fn path(words: &[&str]) -> Option<Vec<&'static Command>> {
    let (first, rest) = words.split_first()?;
    let mut path = vec![command(first)?];
    for w in rest {
        let sub = path.last()?.subcommands.iter().copied().find(|c| c.name == *w)?;
        path.push(sub);
    }
    Some(path)
}

/// The path an old name was renamed to.
pub fn renamed(old: &str) -> Option<Vec<&'static Command>> {
    RENAMED.iter().find(|(o, _)| *o == old).and_then(|(_, words)| path(words))
}

/// The name the binary dispatches a path on: the old name of a renamed
/// command, else the path's words.
pub fn dispatch_name(path: &[&Command]) -> Vec<&'static str> {
    let words: Vec<&'static str> = path.iter().map(|c| c.name).collect();
    match RENAMED.iter().find(|(_, w)| *w == words.as_slice()) {
        Some((old, _)) => vec![old],
        None => words,
    }
}

/// The command a dispatched line names: a top-level command, or a renamed
/// one by its old name (the daemon's client asks with those).
pub fn by_dispatch_name(name: &str) -> Option<&'static Command> {
    command(name).or_else(|| renamed(name).and_then(|p| p.last().copied()))
}

/// Every command with its path, groups' subcommands included, in overview
/// order.
pub fn all() -> Vec<Vec<&'static Command>> {
    fn walk(path: &mut Vec<&'static Command>, out: &mut Vec<Vec<&'static Command>>) {
        out.push(path.clone());
        let subs = path.last().unwrap().subcommands;
        for sub in subs {
            path.push(sub);
            walk(path, out);
            path.pop();
        }
    }
    let mut out = Vec::new();
    for c in COMMANDS {
        walk(&mut vec![*c], &mut out);
    }
    out
}

// ---------------------------------------------------------------------------
// Environment variables the binary reads.
// ---------------------------------------------------------------------------

/// One environment variable `heather` reads at run time. Variables only the
/// test harness or `scripts/` read are theirs to document.
#[derive(Debug)]
pub struct EnvVar {
    pub name: &'static str,
    pub effect: Effect,
    /// `Local`: a `check` or native run with it set is not sent to a daemon
    /// (whose own environment would answer instead).
    pub daemon: Daemon,
    pub help: &'static str,
}

macro_rules! var {
    ($name:literal, $effect:ident, $daemon:ident, $help:literal) => {
        EnvVar { name: $name, effect: Effect::$effect, daemon: Daemon::$daemon, help: $help }
    };
}

pub static ENV: &[EnvVar] = &[
    var!("NO_COLOR", Presentation, None, "any value: plain output on a terminal too"),
    var!("HEATHER_TRACE", Presentation, Local, "as `--trace`: a comma-separated list of traces"),
    var!("HEATHER_LIMITS", Resources, Local, "as `--limits`, which wins over it; it wins over the workspace's `[defaults] limits` (`off`: none)"),
    var!("HEATHER_LIMITS_INHERITED", Internal, None, "set by `heather` for the processes it starts once it has set its limits: they inherit them, and take no workspace default"),
    var!("HEATHER_RUNS", Presentation, None, "`off`: keep no run record (`heather show`); read by the process that runs the check, a daemon's own for a check it serves"),
    var!("HEATHER_KERNEL_WORKERS", Resources, Forward, "as `--kernel-workers`"),
    var!("HEATHER_MODULE_WORKERS", Resources, Local, "how many modules are checked, and images decoded, in parallel"),
    var!("HEATHER_TIMINGS", Presentation, Local, "as `--timings`"),
    var!("HEATHER_TIMINGS_DIR", Presentation, Local, "write a timings table per process into this directory"),
    var!("HEATHER_CACHE_DIR", Location, Forward, "the default `--cache-dir`"),
    var!("HEATHER_LIB_DIR", Location, Forward, "the default `--support-dir`"),
    var!("HEATHER_DAEMON_SOCKET", Location, Forward, "the default `--socket`"),
    var!("HEATHER_NO_DAEMON", Resources, None, "`1`: never use a resident daemon (as `--no-daemon`)"),
    var!("HEATHER_DAEMON", Resources, None, "`0`, `off` or `false`: never use a resident daemon"),
    var!("HEATHER_DAEMON_TIMINGS", Presentation, None, "append request times to this TSV file and live native phases to <stem>.phases.tsv (also local runs)"),
    var!("HEATHER_DAEMON_WORKERS", Resources, None, "the daemon's concurrent client workers"),
    var!("HEATHER_DAEMON_MAX_WORLDS", Resources, None, "how many checked worlds the daemon keeps"),
    var!("HEATHER_DAEMON_SOFT_RSS_MB", Resources, None, "the resident size past which the daemon trims what it keeps"),
    var!("HEATHER_SEMANTIC_IMAGES", Weakens, None, "`accept-stale`: the daemon's native worlds replay stale images (as `--accept-stale-images`)"),
    var!("HEATHER_READS", Selects, Local, "`kernel` or `check`: read values with the kernel's evaluator, or with both and compare, instead of the untrusted one"),
    var!("HEATHER_LEXER", Selects, Local, "`linked`: cut tokens with Heather's own compiled scanner instead of the Rust lexer"),
    var!("HEATHER_OPTIMIZE", Selects, Local, "`off`: compile without the verified optimizer (to measure it)"),
    var!("HEATHER_ELF_ALLOCATOR", Selects, Local, "`both`: check `native elf`'s output under both allocators"),
    var!("HEATHER_KERNEL_SELF_CHECKS", Selects, Local, "`off`, `sampled` or `full`: re-derive what the kernel's memos skip (debug builds only)"),
    var!("HEATHER_MERKLE_SHARE", Presentation, Local, "print a line per declaration the cache hashes (name, prefix length, opacity)"),
    var!("HEATHER_RELOCATION_AUDIT", Presentation, Local, "write a record of module relocations to this file"),
    var!("HEATHER_RELOCATION_DEBUG", Presentation, Local, "say on stderr why a module was or was not moved onto a changed world"),
    var!("HEATHER_LEXER_REPORT", Presentation, Local, "say at exit how many sources the linked scanner answered for"),
    var!("HEATHER_VALUE_METRICS", Presentation, Local, "print the kernel's value-machine counters per module (with the `value-metrics` feature)"),
    var!("HEATHER_OPTIMIZE_TRACE", Presentation, Local, "say what the optimizer's search found, and why a stage declined a function"),
    var!("HEATHER_READ_TRACE", Presentation, Local, "trace evaluator steps, time and peak memory per read, and which evaluator answered"),
    var!("HEATHER_READ_PROFILE", Presentation, None, "list the definitions kernel reads referenced most"),
    var!("HEATHER_CONV_MISS_TRACE", Presentation, None, "sample conversion-cache misses (with the `value-metrics` feature)"),
    var!("HEATHER_CONV_QUERY_TRACE", Presentation, None, "sample conversion queries"),
    var!("HEATHER_TACTIC_PROFILE", Presentation, None, "say where a tactic run's time goes"),
    var!("HEATHER_SAY_TRACE", Presentation, None, "echo each tactic `say` as it is made"),
    var!("HEATHER_SAT_TRACE", Presentation, None, "trace the bit-level decision procedure"),
    var!("HEATHER_LET_REDEX_TRACE", Presentation, None, "trace let-redex reductions in tactic hosting"),
    var!("HEATHER_COUNTEREXAMPLE_TRACE", Presentation, None, "say why a counterexample search found nothing"),
    var!("HEATHER_GENDEF_DECLINES", Presentation, None, "one line per decline of a generated definition's fast path"),
    var!("HEATHER_IMAGE_ATTRIBUTION", Presentation, None, "attribute module image size to what it holds"),
    var!("HEATHER_IMAGE_ATTRIBUTION_BIG", Presentation, None, "with HEATHER_IMAGE_ATTRIBUTION: spell the heaviest slots"),
];

/// One `-Z` switch: a name for an old variable that selects semantics
/// (docs/infrastructure/cli-design.md §5.2). The variable stays an alias.
#[derive(Debug)]
pub struct Switch {
    pub name: &'static str,
    pub var: &'static str,
    pub values: &'static [&'static str],
    pub help: &'static str,
}

pub static Z_SWITCHES: &[Switch] = &[
    Switch { name: "reads", var: "HEATHER_READS", values: &["kernel", "check"], help: "read values with the kernel's evaluator, or with both and compare" },
    Switch { name: "lexer", var: "HEATHER_LEXER", values: &["linked", "rust"], help: "cut tokens with Heather's own compiled scanner, or the Rust lexer (the default)" },
    Switch { name: "optimize", var: "HEATHER_OPTIMIZE", values: &["off", "on"], help: "compile with or without the verified optimizer" },
    Switch { name: "elf-allocator", var: "HEATHER_ELF_ALLOCATOR", values: &["both"], help: "check `native elf`'s output under both allocators" },
    Switch { name: "kernel/self-checks", var: "HEATHER_KERNEL_SELF_CHECKS", values: &["off", "sampled", "full"], help: "re-derive what the kernel's memos skip (debug builds only)" },
];

/// What a trace's value is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TraceValue {
    /// `--trace read`: set to `1`.
    None,
    /// `--trace sat` or `--trace sat=fit`.
    Optional(&'static str),
    /// `--trace conv/miss=<item>`.
    Required(&'static str),
}

/// One `--trace` name: a name for an old `*_TRACE`, `*_PROFILE` or
/// `*_REPORT` variable, which stays an alias.
#[derive(Debug)]
pub struct Trace {
    pub name: &'static str,
    pub var: &'static str,
    pub value: TraceValue,
    pub help: &'static str,
}

pub static TRACES: &[Trace] = &[
    Trace { name: "read", var: "HEATHER_READ_TRACE", value: TraceValue::None, help: "evaluator steps, time and peak memory per read, and which evaluator answered" },
    Trace { name: "read/profile", var: "HEATHER_READ_PROFILE", value: TraceValue::Optional("all"), help: "the definitions kernel reads referenced most" },
    Trace { name: "optimize", var: "HEATHER_OPTIMIZE_TRACE", value: TraceValue::None, help: "what the optimizer's search found, and why a stage declined a function" },
    Trace { name: "conv/miss", var: "HEATHER_CONV_MISS_TRACE", value: TraceValue::Required("<declaration>"), help: "every conversion-cache miss of one declaration (`value-metrics` builds)" },
    Trace { name: "conv/query", var: "HEATHER_CONV_QUERY_TRACE", value: TraceValue::Required("<declaration>[:<every>]"), help: "sampled conversion queries of one declaration (`value-metrics` builds)" },
    Trace { name: "tactic/profile", var: "HEATHER_TACTIC_PROFILE", value: TraceValue::None, help: "where a tactic run's time goes" },
    Trace { name: "tactic/say", var: "HEATHER_SAY_TRACE", value: TraceValue::None, help: "each tactic `say` as it is made" },
    Trace { name: "sat", var: "HEATHER_SAT_TRACE", value: TraceValue::Optional("fit"), help: "the bit-level decision procedure" },
    Trace { name: "let-redex", var: "HEATHER_LET_REDEX_TRACE", value: TraceValue::None, help: "let-redex reductions in tactic hosting" },
    Trace { name: "counterexample", var: "HEATHER_COUNTEREXAMPLE_TRACE", value: TraceValue::None, help: "why a counterexample search found nothing" },
    Trace { name: "gendef/declines", var: "HEATHER_GENDEF_DECLINES", value: TraceValue::None, help: "one line per decline of a generated definition's fast path" },
    Trace { name: "lexer", var: "HEATHER_LEXER_REPORT", value: TraceValue::None, help: "at exit, how many sources the linked scanner answered for" },
    Trace { name: "relocation", var: "HEATHER_RELOCATION_DEBUG", value: TraceValue::None, help: "why a module was or was not moved onto a changed world" },
    Trace { name: "merkle", var: "HEATHER_MERKLE_SHARE", value: TraceValue::None, help: "a line per declaration the cache hashes" },
    Trace { name: "value-metrics", var: "HEATHER_VALUE_METRICS", value: TraceValue::None, help: "the kernel's value-machine counters per module (`value-metrics` builds)" },
    Trace { name: "image/attribution", var: "HEATHER_IMAGE_ATTRIBUTION", value: TraceValue::Required("<file>"), help: "attribute module image size to what it holds, into a file" },
];

/// The variables under which a run stays in this process.
pub fn process_scoped_env() -> impl Iterator<Item = &'static str> {
    ENV.iter().filter(|v| v.daemon == Daemon::Local).map(|v| v.name)
}
