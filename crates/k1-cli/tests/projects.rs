//! Projects of a user, away from the checkout: a copy of the program and its
//! library in one folder, and the project in another.
use std::{fs, io::{BufRead, BufReader}, path::{Path, PathBuf}, process::{Command, Stdio}, sync::mpsc, thread, time::Duration};

fn copy(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let to = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() { copy(&entry.path(), &to) } else { fs::copy(entry.path(), to).unwrap(); }
    }
}

struct Home(PathBuf);
impl Drop for Home {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}
impl Home {
    /// Only a program, in `opt/bin`.
    fn bare(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("heather-projects-{}-{name}", std::process::id()));
        fs::create_dir_all(dir.join("opt/bin")).unwrap();
        fs::copy(env!("CARGO_BIN_EXE_heather"), dir.join("opt/bin/heather")).unwrap();
        // The system can put its temporary folder behind a link.
        Self(dir.canonicalize().unwrap())
    }

    fn new(name: &str) -> Self {
        let home = Self::bare(name);
        copy(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/std"), &home.0.join("opt/share/heather/lib/std"));
        home
    }

    /// With a project from `heather new`, in `hello`.
    fn hello(name: &str) -> Self {
        let home = Self::new(name);
        home.ok(".", &["new", "hello"]);
        home
    }

    fn heather(&self, dir: &str) -> Command {
        let mut command = Command::new(self.0.join("opt/bin/heather"));
        command.current_dir(self.0.join(dir)).env_remove("HEATHER_LIB_DIR");
        command
    }

    fn output(&self, dir: &str, args: &[&str]) -> (bool, String) {
        let out = self.heather(dir).args(args).output().unwrap();
        (out.status.success(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
    }

    fn ok(&self, dir: &str, args: &[&str]) -> String {
        let (ok, text) = self.output(dir, args);
        assert!(ok, "{args:?}: {text}");
        text
    }

    /// Says every one of these.
    fn refuses(&self, dir: &str, args: &[&str], says: &[&str]) {
        let (ok, text) = self.output(dir, args);
        assert!(!ok, "{args:?}: {text}");
        for part in says { assert!(text.contains(part), "{args:?}: expected {part:?} in\n{text}") }
    }

    fn write(&self, path: &str, text: &str) {
        let path = self.0.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn read(&self, path: &str) -> String { fs::read_to_string(self.0.join(path)).unwrap() }

    fn edit(&self, path: &str, from: &str, to: &str) {
        let text = self.read(path);
        assert!(text.contains(from), "{path} has no {from:?}");
        self.write(path, &text.replace(from, to));
    }

    fn names(&self, dir: &str) -> Vec<String> {
        let mut names: Vec<_> = fs::read_dir(self.0.join(dir)).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
        names.sort();
        names
    }
}

#[test]
fn a_new_project_checks_runs_and_builds() {
    let home = Home::new("first");
    assert!(home.ok(".", &["new", "hello"]).contains("cd hello\n  heather check"));
    assert_eq!(home.names("hello"), [".gitignore", "heather.toml", "src"]);
    home.ok("hello", &["fmt", "--check"]);

    let first = home.ok("hello", &["check", "--deny-axioms"]);
    assert!(first.starts_with("hello: checked 3 declarations in 1 file, and "), "{first}");
    // Any folder of the project will do, and nothing is checked twice.
    let again = home.ok("hello/src", &["check", "--deny-axioms"]);
    assert!(again.starts_with("hello: checked 3 declarations in 1 file, and ") && again.contains(" 0 misses"), "{again}");
    assert_eq!(home.ok("hello/src", &["run", "main::sum", "10,20,12"]), "42\n");

    home.edit("hello/src/main.hthr", "Nil => 0", "Nil => 1");
    home.refuses("hello", &["check"], &["src/main.hthr:", "error: ", "theorem sums_to_42"]);
    home.edit("hello/src/main.hthr", "Nil => 1", "Nil => 0");
    home.edit("hello/src/main.hthr", "= sum(xs) + sum(ys)", "= sum(xs)");
    home.refuses("hello", &["check"], &["src/main.hthr:", "omega: counterexample to "]);
    home.edit("hello/src/main.hthr", "= sum(xs)", "= sum(xs) + sum(ys)");
    home.ok("hello", &["check"]);

    home.ok("hello/src", &["build"]);
    assert_eq!(home.names("hello/target"), ["cache", "hello.h", "hello.o"]);
    // Everything went into `target`.
    assert_eq!(home.names("hello"), [".gitignore", "heather.toml", "src", "target"]);
    assert_eq!(home.names("hello/src"), ["main.hthr"]);
    home.write("hello/main.c", "#include \"target/hello.h\"\nint main(void) { const uint64_t xs[] = {10, 20, 12}; return sum(xs, 3) != 42; }\n");
    let cc = Command::new("cc").args(["-std=c99", "-Wall", "-Werror", "main.c", "target/hello.o", "-o", "target/hello"])
        .current_dir(home.0.join("hello")).status().unwrap();
    assert!(cc.success());
    assert!(Command::new(home.0.join("hello/target/hello")).status().unwrap().success());
}

#[test]
fn init_keeps_what_is_there() {
    let home = Home::new("init");
    home.write("old/src/deep/facts.hthr", "fn three -> Nat { 3 }\n");
    home.write("old/.gitignore", "*.o");
    assert!(home.ok("old", &["init"]).contains("with the files that are in src"));
    assert_eq!(home.read("old/.gitignore"), "*.o\n/target\n");
    assert_eq!(home.names("old/src"), ["deep"]);
    assert_eq!(home.read("old/src/deep/facts.hthr"), "fn three -> Nat { 3 }\n");
    assert!(home.ok("old", &["check"]).starts_with("old: checked 1 declaration in 1 file"));
    assert_eq!(home.ok("old", &["run", "deep::facts::three"]), "3\n");
    home.refuses("old", &["build"], &["lists no functions to build", "exports = [\"main::sum\"]"]);
    home.refuses("old", &["init"], &["is a project"]);
    home.refuses(".", &["new", "old"], &["already exists and is not empty", "`heather init`"]);

    // An empty folder gets the starter, and a name that a manifest can have.
    fs::create_dir(home.0.join("My Stuff")).unwrap();
    home.ok("My Stuff", &["init"]);
    assert!(home.read("My Stuff/heather.toml").contains("name = \"My-Stuff\""));
    assert!(home.ok("My Stuff", &["check"]).starts_with("My-Stuff: checked 3 declarations"));
}

#[test]
fn init_stops_at_a_gitignore_it_cannot_read() {
    let home = Home::new("unreadable");
    let latin = b"caf\xe9/\n*.o\n";
    fs::create_dir(home.0.join("old")).unwrap();
    fs::write(home.0.join("old/.gitignore"), latin).unwrap();
    home.refuses("old", &["init"], &["cannot read .gitignore: ", "Nothing was changed"]);
    assert_eq!(fs::read(home.0.join("old/.gitignore")).unwrap(), latin);
    assert_eq!(home.names("old"), [".gitignore"]);

    fs::write(home.0.join("old/.gitignore"), "*.o\n").unwrap();
    home.ok("old", &["init"]);
    assert_eq!(home.read("old/.gitignore"), "*.o\n/target\n");
}

#[test]
fn a_failed_import_says_what_to_write() {
    let home = Home::hello("imports");
    home.write("hello/src/shapes/square.hthr", "import super::missing;");
    home.write("hello/src/shapes/circle.hthr", "fn one -> Nat { 1 }");
    let file = "src/shapes/square.hthr";
    for (import, says) in [
        ("import std::nmu;", "Did you mean `std::num`?"),
        ("import mian;", "Did you mean `main`?"),
        ("import std::num::gcd;", "write `import std::num::{gcd};`"),
        ("import circle;", "write `import self::circle;`"),
        ("import super::super::up;", "src, the folder where imports start"),
    ] {
        home.write(&format!("hello/{file}"), import);
        home.refuses("hello", &["check"], &[&format!("{file}:1:1: error: "), import, says]);
    }
    home.write(&format!("hello/{file}"), "import self::circle; import shapes::circle; fn two -> Nat { Succ(one) }");
    home.ok("hello", &["check"]);

    // Which of two files `std::x` means must not be a matter of luck.
    home.write("hello/src/std/x.hthr", "");
    home.refuses("hello", &["check"], &["src/std: `std` is a part of Heather's library", "Rename it"]);
}

#[test]
fn mistakes_in_the_manifest_are_shown_in_it() {
    let home = Home::hello("manifest");
    let good = home.read("hello/heather.toml");
    for (from, to, args, says) in [
        ("name =", "nmae =", ["check"], "heather.toml:2:1: error: unknown key `nmae`\nnmae = \"hello\"\n^^^^\nDid you mean `name`?"),
        (concat!("\"", env!("CARGO_PKG_VERSION"), "\""), "\"99.1\"", ["check"], "this project is for Heather 99.1, and this is Heather "),
        (concat!("\"", env!("CARGO_PKG_VERSION"), "\""), "\"99.1\"", ["run"], ""),
        ("main::sum", "main::smu", ["build"], "Did you mean `main::sum`?"),
        ("main::sum", "mian::sum", ["build"], "Did you mean `main`?"),
        ("main::sum", "main::sum_append", ["build"], "takes and gives only Nat, Bool and List<Nat>"),
    ] {
        home.edit("hello/heather.toml", from, to);
        home.refuses("hello/src", &args, &[says]);
        home.write("hello/heather.toml", &good);
    }
    home.ok("hello", &["check"]);
}

#[test]
fn a_missing_library_says_where_it_belongs() {
    let home = Home::bare("library");
    let place = home.0.join("opt/share/heather/lib");
    // A `lib` in the working directory is the user's own.
    home.write("work/lib/std/core.hthr", "fn mine -> Nat { 0 }");
    home.write("work/a.hthr", "import std::core;");
    home.write("work/b.hthr", "fn f -> Nat { 0 }");
    home.refuses("work", &["check", "a.hthr"], &["a.hthr:1:1: error: cannot import std::core: Heather's library was not found",
        place.to_str().unwrap(), "set HEATHER_LIB_DIR"]);
    // It is only missed when something needs it.
    home.ok("work", &["check", "b.hthr"]);

    let with = |lib: &Path| {
        let out = home.heather("work").env("HEATHER_LIB_DIR", lib).args(["check", "a.hthr"]).output().unwrap();
        (out.status.success(), String::from_utf8(out.stderr).unwrap())
    };
    assert_eq!(with(&home.0.join("work/lib")), (true, String::new()));
    // A wrong setting is a mistake, even when another library could be found.
    copy(&home.0.join("work/lib"), &place);
    home.ok("work", &["check", "a.hthr"]);
    let (ok, text) = with(&home.0.join("nowhere"));
    assert!(!ok && text.contains("HEATHER_LIB_DIR is ") && text.contains("Set it to the folder that contains `std`"), "{text}");
    assert!(home.ok("work", &["--version"]).contains(&format!("library: {}", place.display())));
}

#[test]
fn commands_know_where_they_are() {
    let home = Home::hello("places");
    for command in ["check", "build", "watch", "fmt"] {
        home.refuses(".", &[command], &["there is no heather.toml in this folder or above it", "`heather new <name>`"]);
    }
    home.refuses(".", &["run", "main::sum", "1"], &["there is no heather.toml", "`heather run file.hthr::main::sum`"]);
    home.refuses(".", &["chekc"], &["Did you mean `heather check`?"]);

    // One file needs no project, and uses the library all the same.
    home.write("one.hthr", "import std::num; fn five -> Nat { 2 + 3 }");
    home.ok(".", &["check", "one.hthr"]);
    assert_eq!(home.ok(".", &["run", "one.hthr::five"]), "5\n");
    // Another copy of the library, as when working on Heather itself.
    copy(&home.0.join("opt/share/heather/lib"), &home.0.join("heather/lib"));
    home.write("heather/lib/std/ours.hthr", "import std::num; fn six -> Nat { 6 }");
    home.write("heather/lib/std/more.hthr", "import std::ours; fn seven -> Nat { six + 1 }");
    home.ok("heather", &["check", "lib/std/more.hthr"]);
    // A file of a project belongs to it, wherever the command was typed.
    assert!(home.ok(".", &["check", "hello/src/main.hthr"]).starts_with("hello"));
    assert!(home.0.join("hello/target/cache").is_dir());

    fs::rename(home.0.join("hello/src/main.hthr"), home.0.join("hello/main.hthr")).unwrap();
    home.refuses("hello", &["check"], &["src has no .hthr files", "Move main.hthr there"]);
}

#[test]
fn run_explains_what_a_function_takes() {
    let home = Home::hello("run");
    for (args, answer) in [(["main::sum", "[]"], "0\n"), (["main::sum", "[1, 2]"], "3\n")] {
        assert_eq!(home.ok("hello", &[&["run"], &args[..]].concat()), answer);
    }
    home.refuses("hello", &["run", "main::sum"], &["main::sum takes a list such as 10,20,12. You gave nothing."]);
    home.refuses("hello", &["run", "main::sum", "ten"], &["`ten` is not a list such as 10,20,12"]);
    home.refuses("hello", &["run", "main::sum", "18446744073709551615,1"], &["too big for 64 bits"]);
    home.refuses("hello", &["run", "main::smu", "1"], &["Did you mean `main::sum`?"]);
    home.write("hello/src/times.hthr", "import std::num; fn twice(n: Nat) -> Nat { n * 2 }");
    home.refuses("hello", &["run", "times::twice", "4"], &["it uses `*`", "can't be compiled yet"]);
}

#[test]
fn watch_checks_again_after_an_edit() {
    let home = Home::hello("watch");
    let mut child = home.heather("hello/src").arg("watch").stdout(Stdio::piped()).stderr(Stdio::null()).spawn().unwrap();
    let (send, lines) = mpsc::channel();
    let out = BufReader::new(child.stdout.take().unwrap());
    thread::spawn(move || for line in out.lines() { if send.send(line.unwrap()).is_err() { break } });
    // Lines up to the one that says it is waiting.
    let round = || {
        let mut seen = vec![];
        loop {
            let line = lines.recv_timeout(Duration::from_secs(60)).ok()?;
            if line.starts_with("Watching this project.") { return Some(seen.join("\n")) }
            seen.push(line)
        }
    };
    let rounds = [
        round(),
        { home.edit("hello/src/main.hthr", "Nil => 0", "Nil => 10"); round() },
        { home.edit("hello/src/main.hthr", "Nil => 10", "Nil => 0"); round() },
    ];
    child.kill().unwrap();
    child.wait().unwrap();
    let passed = rounds.each_ref().map(|r| r.as_ref().map(|text| text.contains("checked 3 declarations")));
    assert_eq!(passed, [Some(true), Some(false), Some(true)], "{rounds:?}");
}
