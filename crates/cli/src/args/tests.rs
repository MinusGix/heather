use super::*;
use std::path::Path;

fn words(s: &str) -> Vec<String> {
    s.split_whitespace().map(String::from).collect()
}

fn run(s: &str) -> Vec<String> {
    match front_door(&words(s)) {
        Ok(Outcome::Run(v)) => v,
        other => panic!("`{s}`: expected a run, got {other:?}"),
    }
}

fn refuse(s: &str) -> CliError {
    match front_door(&words(s)) {
        Err(e) => e,
        other => panic!("`{s}`: expected a refusal, got {other:?}"),
    }
}

#[test]
fn canonical_spelling() {
    assert_eq!(run("check --cache-dir=d f.hthr"), words("check --cache-dir d f.hthr"));
    assert_eq!(run("check -Llib/std f.hthr"), words("check -L lib/std f.hthr"));
    assert_eq!(run("compile-x86 f.hthr g -o g.s --item-timings t.tsv"), words("compile-x86 f.hthr g -o g.s --timings t.tsv"));
    assert_eq!(run("compile-x86 f.hthr g -o g.s --explain-optimizer=all"), words("compile-x86 f.hthr g -o g.s --explain-optimizer=all"));
    assert_eq!(run("native owned f.hthr g --explain-optimizer=all"), words("compile-owned f.hthr g --explain-optimizer=all"));
    assert_eq!(run("compile-owned f.hthr g -o g.s"), words("compile-owned f.hthr g --asm g.s"));
    // A value is the next word, whatever it is, as the parsers always read it.
    assert_eq!(run("check --timings - f.hthr"), words("check --timings - f.hthr"));
    assert_eq!(run("compile-owned f.hthr g --arg -5"), words("compile-owned f.hthr g --arg -5"));
}

#[test]
fn leading_global_flags_follow_the_command() {
    assert_eq!(run("--limits dev check f.hthr"), words("check --limits dev f.hthr"));
    assert_eq!(run("--limits=dev daemon status"), words("daemon status --limits=dev"));
}

#[test]
fn double_dash_only_where_declared() {
    assert_eq!(run("eval f.hthr -- -1"), words("eval f.hthr -- -1"));
    // After `--`, `--help` is a term, not a request for help.
    assert_eq!(run("eval f.hthr -- --help"), words("eval f.hthr -- --help"));
    let e = refuse("check -- f.hthr");
    assert_eq!(e.code, "cli/unknown-flag");
    assert!(e.helps[0].contains("reads no `--`"), "{e:?}");
}

#[test]
fn typo_is_refused_with_the_nearest_flag() {
    let e = refuse("check --acept-stale-images f.hthr");
    assert_eq!(e.code, "cli/unknown-flag");
    assert!(e.message.contains("unknown option `--acept-stale-images` for `heather check`"), "{e:?}");
    assert_eq!(e.helps, vec!["did you mean `--accept-stale-images`?".to_string()]);
    assert!(e.render().contains("= usage: heather check [options] <target>..."), "{}", e.render());
    // An alias is suggested by its flag's name.
    let e = refuse("compile-x86 f g -o g.s --item-timing t");
    assert_eq!(e.helps, vec!["did you mean `--timings`?".to_string()]);
}

#[test]
fn another_commands_flag_says_whose_it_is() {
    let e = refuse("eval f.hthr t --build-only");
    assert!(e.helps.iter().any(|h| h.contains("`heather check`")), "{e:?}");
}

#[test]
fn hidden_flags_are_never_suggested() {
    let e = refuse("check --build-worke f.hthr");
    assert!(e.helps.iter().all(|h| !h.contains("--build-worker")), "{e:?}");
    // …but still accepted, as the scheduler starts workers with it.
    assert_eq!(run("check --build-worker --cache"), words("check --build-worker --cache"));
}

#[test]
fn values() {
    assert_eq!(refuse("check f.hthr --cache=yes").code, "cli/unexpected-value");
    assert_eq!(refuse("check f.hthr --cache-dir").code, "cli/missing-value");
    assert_eq!(refuse("check f.hthr --cache-dir=").code, "cli/missing-value");
    assert_eq!(refuse("compile-x86 f g -o g.s --explain-optimizer=").code, "cli/missing-value");
    assert_eq!(refuse("--limits").code, "cli/missing-value");
}

#[test]
fn argument_counts() {
    let e = refuse("check --cache");
    assert_eq!(e.code, "cli/missing-argument");
    assert!(e.message.contains("needs <target>..."), "{e:?}");
    let e = refuse("eval f.hthr");
    assert!(e.message.contains("needs <file.hthr> <term>"), "{e:?}");
    let e = refuse("sat a.cnf b.cnf");
    assert_eq!(e.code, "cli/unexpected-argument");
    let e = refuse("daemon restart");
    assert!(e.helps.iter().any(|h| h.contains("status, stop")), "{e:?}");
    assert_eq!(run("daemon stop --socket s"), words("daemon stop --socket s"));
    assert_eq!(run("write-elf f.hthr -o out"), words("write-elf f.hthr -o out"));
}

#[test]
fn unknown_command() {
    let e = refuse("chekc f.hthr");
    assert_eq!(e.code, "cli/unknown-command");
    assert_eq!(e.helps, vec!["did you mean `heather check`?".to_string()]);
    assert_eq!(refuse("help chekc").helps, vec!["did you mean `heather help check`?".to_string()]);
}

#[test]
fn help_goes_to_stdout_and_exits_zero() {
    for line in ["help", "--help", "-h", "help check", "check --help", "check -h", "export-k0 --help", "daemon status --help", "help daemon stop", "help env", "help limits", "help --json", "version"] {
        match front_door(&words(line)) {
            Ok(Outcome::Print { stdout: true, code: 0, text }) => assert!(!text.is_empty(), "{line}"),
            other => panic!("`{line}`: {other:?}"),
        }
    }
    // A bare `heather` is a usage error, as it always was.
    assert!(matches!(front_door(&[]), Ok(Outcome::Print { stdout: false, code: 2, .. })));
    let Ok(Outcome::Print { text, .. }) = front_door(&words("export-k0 --help")) else { unreachable!() };
    assert!(text.contains("usage: heather export k0"), "{text}");
}

#[test]
fn short_help_lists_common_options_and_points_at_the_rest() {
    let Ok(Outcome::Print { text, .. }) = front_door(&words("check -h")) else { unreachable!() };
    assert!(text.contains("--deny-axioms"), "{text}");
    assert!(!text.contains("--build-jobs"), "{text}");
    assert!(text.contains("`heather check --help`"), "{text}");
    let Ok(Outcome::Print { text, .. }) = front_door(&words("check --help")) else { unreachable!() };
    assert!(text.contains("--build-jobs") && text.contains("Examples:") && text.contains("Exit codes"), "{text}");
    assert!(!text.contains("--build-worker"), "a protocol flag is not listed: {text}");
}

#[test]
fn every_example_is_a_command_line_the_spec_accepts() {
    fn all(path: &mut Vec<&'static Command>, out: &mut Vec<String>) {
        let c = *path.last().unwrap();
        out.extend(c.examples.iter().map(|e| e.to_string()));
        for sub in c.subcommands {
            path.push(sub);
            all(path, out);
            path.pop();
        }
    }
    let mut examples = Vec::new();
    for c in spec::COMMANDS {
        all(&mut vec![*c], &mut examples);
    }
    assert!(examples.len() >= spec::COMMANDS.len());
    for e in examples {
        let w = shell_words(&e);
        assert_eq!(w[0], "heather", "{e}");
        match front_door(&w[1..]) {
            // `heather x` alone lists the tasks.
            Ok(Outcome::Run(_) | Outcome::Print { code: 0, .. }) => {}
            // `build` checks its file exists, and examples name files from
            // the repository's root, not this crate's (the tests' cwd).
            Err(err) if err.code == "cli/unknown-target"
                && err.message.strip_prefix("no file `").and_then(|m| m.strip_suffix('`'))
                    .is_some_and(|f| Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(f).is_file()) => {}
            other => panic!("example `{e}`: {other:?}"),
        }
    }
}

/// Words of a command line with `'single quotes'`, enough for the examples.
fn shell_words(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut quoted = false;
    for c in s.chars() {
        match c {
            '\'' => quoted = !quoted,
            c if c.is_whitespace() && !quoted => {
                if !cur.is_empty() {
                    out.push(std::mem::take(&mut cur));
                }
            }
            c => cur.push(c),
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

#[test]
fn a_command_spells_each_flag_once() {
    fn check(path: &str, c: &Command) {
        let mut seen: Vec<&str> = Vec::new();
        for f in c.all_flags() {
            for s in std::iter::once(f.name).chain(f.aliases.iter().copied()) {
                assert!(!seen.contains(&s), "{path}: `{s}` is declared twice");
                seen.push(s);
            }
        }
        for sub in c.subcommands {
            check(&format!("{path} {}", sub.name), sub);
        }
    }
    let mut names: Vec<&str> = spec::COMMANDS.iter().map(|c| c.name).collect();
    names.sort();
    names.dedup();
    assert_eq!(names.len(), spec::COMMANDS.len(), "two commands share a name");
    for c in spec::COMMANDS {
        check(c.name, c);
    }
}

/// A flag name means one kind of thing everywhere (design §4.1). These names
/// grew two before the spec existed; a new one fails here.
const ARITY_DRIFT: &[&str] = &["--json"];

#[test]
fn a_flag_name_takes_one_kind_of_value() {
    use std::collections::BTreeMap;
    let mut seen: BTreeMap<&str, (bool, &str)> = BTreeMap::new();
    for c in spec::COMMANDS.iter().flat_map(|c| std::iter::once(*c).chain(c.subcommands.iter().copied())) {
        for f in c.flags {
            let takes = !matches!(f.arity, Arity::Switch);
            if let Some((t, first)) = seen.get(f.name) {
                assert!(*t == takes || ARITY_DRIFT.contains(&f.name), "`{}` takes a value in `{first}` but not in `{}`, or the reverse", f.name, c.name);
            } else {
                seen.insert(f.name, (takes, c.name));
            }
        }
    }
}

#[test]
fn the_daemon_runs_locally_under_the_same_variables_as_before() {
    // `daemon.rs`'s `has_process_scoped_env` list before the spec.
    let mut before = vec![
        "HEATHER_LIMITS", "HEATHER_LEXER", "HEATHER_LEXER_REPORT", "HEATHER_KERNEL_SELF_CHECKS",
        "HEATHER_VALUE_METRICS", "HEATHER_RELOCATION_AUDIT", "HEATHER_RELOCATION_DEBUG", "HEATHER_MERKLE_SHARE",
        "HEATHER_MODULE_WORKERS", "HEATHER_TIMINGS", "HEATHER_TIMINGS_DIR", "HEATHER_ELF_ALLOCATOR",
        "HEATHER_OPTIMIZE", "HEATHER_OPTIMIZE_TRACE", "HEATHER_READS", "HEATHER_READ_TRACE",
        // P2: `--trace`'s variable. It names traces that were local, so it is.
        "HEATHER_TRACE",
    ];
    let mut now: Vec<&str> = spec::process_scoped_env().collect();
    before.sort();
    now.sort();
    assert_eq!(now, before);
}

#[test]
fn the_daemon_runs_locally_under_the_same_check_flags_as_before() {
    for f in ["--limits", "--build-jobs", "--build-only", "--build-first", "--build-times", "--unbuilt", "--build-worker", "--fix"] {
        assert!(forces_local("check", f), "{f}");
    }
    for f in ["--cache", "--cache-dir", "-L", "--only", "--kernel-workers", "--timings", "--review"] {
        assert!(!forces_local("check", f), "{f}");
    }
    for f in ["-L", "--cache-dir", "--kernel-workers", "--world", "--only", "--timings", "--item-timings", "--limits"] {
        assert!(takes_value("check", f), "{f}");
    }
    assert!(!takes_value("check", "--cache"));
    assert!(!takes_value("check", "--cache-dir=d"));
}

#[test]
fn nearest_is_conservative() {
    assert_eq!(distance("chekc", "check"), 1);
    assert_eq!(nearest("--cahce", ["--cache", "--cache-dir"].into_iter()), Some("--cache"));
    assert_eq!(nearest("--zzz", ["--cache"].into_iter()), None);
}

#[test]
fn help_json_is_json() {
    let text = help::spec_json();
    let mut p = JsonCheck { s: text.trim_end().as_bytes(), i: 0 };
    p.value();
    assert_eq!(p.i, p.s.len(), "trailing bytes after the JSON value");
    for c in spec::COMMANDS {
        assert!(text.contains(&format!("\"name\":\"{}\"", c.name)), "{}", c.name);
    }
    assert!(text.starts_with("{\"schema\":\"heather-cli-spec/1\""));
}

#[test]
fn help_json_takes_one_command() {
    let one = |line: &str| match front_door(&words(line)) {
        Ok(Outcome::Print { text, stdout: true, code: 0 }) => text,
        other => panic!("`{line}`: expected the spec, got {other:?}"),
    };
    for (line, path) in [("help --json build", "[\"build\"]"), ("help --json native owned", "[\"native\",\"owned\"]"),
        ("help --json compile-x86", "[\"native\",\"x86\"]")]
    {
        let text = one(line);
        let mut p = JsonCheck { s: text.trim_end().as_bytes(), i: 0 };
        p.value();
        assert_eq!(p.i, p.s.len(), "`{line}`: trailing bytes after the JSON value");
        assert!(text.contains(&format!("\"path\":{path}")), "`{line}`: {text}");
        assert!(text.len() < help::spec_json().len() / 4, "`{line}` is not scoped");
    }
    assert!(refuse("help --json agents").message.contains("is a help topic"));
    assert_eq!(refuse("help --json chek").code, "cli/unknown-command");
    assert_eq!(refuse("help --json check nothing").code, "cli/unknown-command");
}

/// A strict JSON syntax check, enough to hold `help --json` to the grammar.
struct JsonCheck<'a> {
    s: &'a [u8],
    i: usize,
}

impl JsonCheck<'_> {
    fn peek(&self) -> u8 {
        *self.s.get(self.i).unwrap_or_else(|| panic!("JSON ends early at {}", self.i))
    }
    fn eat(&mut self, b: u8) {
        assert_eq!(self.peek(), b, "at byte {}", self.i);
        self.i += 1;
    }
    fn value(&mut self) {
        match self.peek() {
            b'{' => {
                self.eat(b'{');
                if self.peek() == b'}' {
                    self.i += 1;
                    return;
                }
                loop {
                    self.string();
                    self.eat(b':');
                    self.value();
                    if self.peek() == b',' { self.i += 1; } else { break; }
                }
                self.eat(b'}');
            }
            b'[' => {
                self.eat(b'[');
                if self.peek() == b']' {
                    self.i += 1;
                    return;
                }
                loop {
                    self.value();
                    if self.peek() == b',' { self.i += 1; } else { break; }
                }
                self.eat(b']');
            }
            b'"' => self.string(),
            b't' => self.word(b"true"),
            b'f' => self.word(b"false"),
            b'n' => self.word(b"null"),
            b'0'..=b'9' => while self.i < self.s.len() && self.s[self.i].is_ascii_digit() { self.i += 1 },
            other => panic!("unexpected `{}` at {}", other as char, self.i),
        }
    }
    fn word(&mut self, w: &[u8]) {
        assert_eq!(&self.s[self.i..self.i + w.len()], w);
        self.i += w.len();
    }
    fn string(&mut self) {
        self.eat(b'"');
        loop {
            match self.peek() {
                b'"' => break,
                b'\\' => {
                    self.i += 1;
                    match self.peek() {
                        b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => self.i += 1,
                        b'u' => self.i += 5,
                        other => panic!("bad escape `\\{}`", other as char),
                    }
                }
                c if c < 0x20 => panic!("raw control byte in a string at {}", self.i),
                _ => self.i += 1,
            }
        }
        self.eat(b'"');
    }
}

#[test]
fn an_old_name_runs_as_before_and_a_new_path_runs_as_the_old_name() {
    // The dispatch name `main` and the daemon read stays the old one, so
    // neither changed with the tree.
    assert_eq!(run("compile-x86 f.hthr g -o g.s"), words("compile-x86 f.hthr g -o g.s"));
    assert_eq!(run("native x86 f.hthr g -o g.s"), words("compile-x86 f.hthr g -o g.s"));
    assert_eq!(run("obj lift f.o sym"), run("lift-obj f.o sym"));
    assert_eq!(run("export web f.hthr -o d"), run("web-bundle f.hthr -o d"));
    assert_eq!(run("dev sat f.cnf"), words("sat f.cnf"));
    for (old, path) in spec::RENAMED {
        assert_eq!(spec::dispatch_name(&spec::path(path).unwrap()), vec![*old], "{old}");
    }
}

#[test]
fn a_group_alone_or_with_an_unknown_command_lists_its_commands() {
    let e = refuse("native");
    assert_eq!(e.code, "cli/unknown-command");
    assert!(e.notes.iter().any(|n| n.contains("x86") && n.contains("owned")), "{e:?}");
    let e = refuse("native x68 f.hthr");
    assert_eq!(e.helps, vec!["did you mean `heather native x86`?".to_string()]);
    // An old name a letter off is pointed at its new one.
    assert_eq!(refuse("compile-x8 f").helps, vec!["did you mean `heather native x86`?".to_string()]);
}

#[test]
fn build_and_run_are_compile_owned_with_emit_spelled_out() {
    // The fixtures by absolute path: the suite runs test binaries from the
    // repository's root, not this crate's.
    let d = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures");
    let f = format!("{d}/good.hthr");
    assert_eq!(run(&format!("build {f}::double")), words(&format!("compile-owned {f} double --elf double")));
    assert_eq!(
        run(&format!("build {f}::double --emit asm,elf -o out/d")),
        words(&format!("compile-owned {f} double --asm out/d.s --elf out/d"))
    );
    assert_eq!(
        run(&format!("build {f}::double --explain-optimizer=all")),
        words(&format!("compile-owned {f} double --elf double --explain-optimizer=all"))
    );
    assert_eq!(
        run(&format!("run {f}::double --explain-optimizer -- 3")),
        words(&format!("compile-owned {f} double --run --explain-optimizer --arg 3"))
    );
    // A report needs the executable; a path given to a kind wins over `-o`.
    assert_eq!(
        run(&format!("build {f}::double --emit report,asm=x.s")),
        words(&format!("compile-owned {f} double --asm x.s --elf double --report"))
    );
    assert_eq!(
        run(&format!("run {f}::double --no-certify -- 3 4")),
        words(&format!("compile-owned {f} double --run --no-certify --arg 3 --arg 4"))
    );
    // A module name goes through the search path like an import; the file
    // it finds is shown from the current directory when it is under it.
    let cwd = std::env::current_dir().unwrap();
    let shown = std::path::Path::new(&f).strip_prefix(&cwd).map(|p| p.display().to_string()).unwrap_or_else(|_| f.clone());
    assert_eq!(run(&format!("build -L {d} good::double")), words(&format!("compile-owned {shown} double --elf double -L {d}")));

    // `run` writes nothing, so it has no `--emit`: the refusal names `build`.
    let e = refuse(&format!("run {f}::double --emit asm"));
    assert_eq!(e.code, "cli/unknown-flag");
    assert!(e.helps.iter().any(|h| h.contains("`heather build`")), "{e:?}");
    assert_eq!(refuse(&format!("build {f}::double --emit pdf")).code, "cli/bad-value");
    assert_eq!(refuse(&format!("build {d}/nosuch.hthr::f")).code, "cli/unknown-target");
    assert_eq!(refuse("build good").code, "cli/unknown-target");
}

#[test]
fn fix_is_check_fix_and_dry_run_or_diff_need_it() {
    assert_eq!(run("fix --dry-run --diff f.hthr"), words("check --fix --dry-run --diff f.hthr"));
    let e = refuse("check --diff f.hthr");
    assert_eq!(e.code, "cli/flag-conflict");
    assert!(e.helps.iter().any(|h| h.contains("heather fix --dry-run --diff")), "{e:?}");
}
