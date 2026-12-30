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
        // Not `fs::copy`: a process that another test starts meanwhile has our open
        // file for a moment, and then the copy can't run, because it is "busy".
        assert!(Command::new("cp").arg(env!("CARGO_BIN_EXE_heather")).arg(dir.join("opt/bin/heather")).status().unwrap().success());
        // The system can put its temporary folder behind a link.
        Self(dir.canonicalize().unwrap())
    }

    fn new(name: &str) -> Self {
        let home = Self::bare(name);
        for part in ["std", "native", "x86"] {
            copy(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib").join(part), &home.0.join("opt/share/heather/lib").join(part));
        }
        // Checking the compiler takes a minute, and other tests have done it.
        let checked = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/k1-cache");
        fs::create_dir_all(&checked).unwrap();
        fs::create_dir(home.0.join("cache")).unwrap();
        std::os::unix::fs::symlink(checked.canonicalize().unwrap(), home.0.join("cache/heather")).unwrap();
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
        command.current_dir(self.0.join(dir)).env_remove("HEATHER_LIB_DIR").env("XDG_CACHE_HOME", self.0.join("cache"));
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

    let first = home.ok("hello", &["check"]);
    assert!(first.starts_with("hello: checked 4 declarations in 1 file, and "), "{first}");
    // Any folder of the project will do, and nothing is checked twice.
    let again = home.ok("hello/src", &["check"]);
    assert!(again.starts_with("hello: checked 4 declarations in 1 file, and ") && again.contains(" 0 misses"), "{again}");
    // The first run after a change of the checker also says that it checks the compiler first.
    let sum = home.ok("hello/src", &["run", "main::sum", "10,20,12"]);
    assert_eq!(sum.lines().next(), Some("42"), "{sum}");

    let good = home.read("hello/src/main.hthr");
    for (from, to, says) in [
        ("so_far + x;", "so_far + x + 1;", "theorem sums_to_42"),
        ("= total(xs) {", "= total(xs) + 1 {", "bv_decide: the goal can be false"),
    ] {
        home.edit("hello/src/main.hthr", from, to);
        home.refuses("hello", &["check"], &["src/main.hthr:", "error: ", says]);
        home.write("hello/src/main.hthr", &good);
    }
    home.ok("hello", &["check"]);

    let said = home.ok("hello/src", &["build", "--timings"]);
    for part in ["Proved: ", " s  open the library", " s  question check the proof"] { assert!(said.contains(part), "{part}: {said}"); }
    assert_eq!(home.names("hello/target"), ["cache", "hello.h", "hello.o"]);
    // The project keeps its own modules, and all projects share the library's.
    let receipts = heather_k1_modules::folder(&home.0.join("hello/target/cache")).join("receipts");
    let receipts = fs::read_dir(receipts).unwrap().count();
    assert!(receipts <= 3, "{receipts}");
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
    home.write("old/src/deep/facts.hthr", "import std::data::bitvec::core;\nfn three -> u64 { 3 }\n");
    home.write("old/.gitignore", "*.o");
    assert!(home.ok("old", &["init"]).contains("with the files that are in src"));
    assert_eq!(home.read("old/.gitignore"), "*.o\n/target\n");
    assert_eq!(home.names("old/src"), ["deep"]);
    assert_eq!(home.read("old/src/deep/facts.hthr"), "import std::data::bitvec::core;\nfn three -> u64 { 3 }\n");
    assert!(home.ok("old", &["check"]).starts_with("old: checked 1 declaration in 1 file"));
    assert!(home.ok("old", &["run", "deep::facts::three"]).starts_with("3\n"));
    home.refuses("old", &["build"], &["this project has nothing to build", "exports = [\"main::sum\"]"]);
    home.refuses("old", &["init"], &["is a project"]);
    home.refuses(".", &["new", "old"], &["already exists and is not empty", "`heather init`"]);

    // An empty folder gets the starter, and a name that a manifest can have.
    fs::create_dir(home.0.join("My Stuff")).unwrap();
    home.ok("My Stuff", &["init"]);
    assert!(home.read("My Stuff/heather.toml").contains("name = \"My-Stuff\""));
    assert!(home.ok("My Stuff", &["check"]).starts_with("My-Stuff: checked 4 declarations"));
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
        ("import std::num::isqrt;", "write `import std::num::{isqrt};`"),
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
        ("main::sum", "main::sum_is_total", ["build"], "main.hthr has no `fn` of this name, and only a function has code"),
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
    home.write("one.hthr", "import std::data::bitvec::core; fn five -> u64 { 2 + 3 }");
    home.ok(".", &["check", "one.hthr"]);
    assert!(home.ok(".", &["run", "one.hthr::five"]).starts_with("5\n"));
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

/// A `main` that takes nothing, declared with `()` and as a value. The program calls it as it is declared.
#[test]
fn a_program_can_take_nothing() {
    let home = Home::hello("nothing");
    for (head, status) in [("fn main()", 3), ("fn main", 4)] {
        home.write("hello/src/main.hthr", &format!("import std::world;\n{head} → u8 {{ {status} }}\n"));
        let out = home.heather("hello").arg("run").output().unwrap();
        assert_eq!(out.status.code(), Some(status), "{head}: {}", String::from_utf8_lossy(&out.stderr));
    }
}

#[test]
fn run_calls_the_compiled_function() {
    let home = Home::hello("run");
    home.write("hello/src/more.hthr", "import std::num::nat;
import std::word;
fn is_digit(c: u8) → Bool { c - b'0' < 10 }
fn product(x, y: u32) → u32 { x * y }
fn both(x, y: u64) → Pair<u64, u64> { (x + y, x - y) }
fn next(x: u8, up: Bool) → Option<u8> { if up { Some(x + 1) } else { None } }
fn at(xs: List<u64>, i: u64, h: i.to_nat() < xs.len()) → u64 { xs[i] }
fn known(xs: List<u64>, h: xs == [1]) → u64 { 1 }
fn same(xs: List<u16>) → List<u16> { xs }
fn seven() → u64 { 7 }
fn eight → u64 { 8 }
fn second(xs: List<u8>, ys: List<u64>) → List<u64> { ys }
fn primes() → List<u8> { [2, 3, 5] }
fn many(xs, ys, zs: List<u8>, n: u64) → u64 { n }
fn fact(n: u64) → u64 decreases n.to_nat() { if n = 0 { 1 } else { n * fact(n - 1) } }
struct Digit { value: u64, small: value < 10 }
fn next_digit(d: Digit) → u64 { d.value + 1 }
struct Known { xs: List<u64>, one: xs == [1] }
fn of_known(k: Known) → u64 { 1 }
");
    // Nothing here needs a C compiler, or a folder where one could be.
    let run = |args: &[&str]| {
        let out = home.heather("hello").env("PATH", "").arg("run").args(args).output().unwrap();
        String::from_utf8([out.stdout, out.stderr].concat()).unwrap()
    };
    for (args, answer) in [
        (&["main::sum", "[]"][..], "0\n"),
        (&["main::sum", "[1, 2]"], "3\n"),
        (&["main::sum", "18446744073709551615,2"], "1\n"),
        (&["more::is_digit", "57"], "true\n"),
        (&["more::product", "70000", "70000"], "605032704\n"),
        (&["more::both", "3", "5"], "(8, 18446744073709551614)\n"),
        (&["more::next", "255", "true"], "Some(0)\n"),
        (&["more::next", "255", "false"], "None\n"),
        (&["more::same", "1,2,65535"], "[1, 2, 65535]\n"),
        (&["more::seven"], "7\n"),
        (&["more::eight"], "8\n"),
        (&["more::second", "1,2,3", "7,18446744073709551615"], "[7, 18446744073709551615]\n"),
        // This list is in the program, not among the arguments.
        (&["more::primes"], "[2, 3, 5]\n"),
        // More than 6 register arguments work through the proved Standalone CLI runner.
        (&["more::many", "1", "2", "3", "4"], "4\n"),
        // Recursion works in `heather run` through Standalone's system stack.
        (&["more::fact", "0"], "1\n"),
        (&["more::fact", "5"], "120\n"),
        (&["more::at", "1,2", "1"], "2\n"),
        (&["more::next_digit", "9"], "10\n"),
    ] {
        assert_eq!(run(args), answer, "{args:?}");
    }
    let long = (0..3000).map(|n| n.to_string()).collect::<Vec<_>>().join(", ");
    assert_eq!(run(&["more::same", &long]), format!("[{long}]\n"));
    for (args, says) in [
        (&["main::sum"][..], "main::sum takes a list such as 10,20,12. You gave nothing."),
        (&["main::sum", "ten"], "`ten` is not a list such as 10,20,12"),
        (&["more::product", "1", "4294967296"], "`4294967296` is not a number up to 4294967295, which more::product takes as argument 2."),
        (&["main::smu", "1"], "Did you mean `main::sum`?"),
        (&["main::total", "1"], "Use a loop"),
        (&["more::at", "1,2", "2"], "more::at stopped, because `h: i.to_nat() < xs.len()` does not hold for these arguments."),
        (&["more::next_digit", "10"], "more::next_digit stopped, because `d: Digit` does not hold for these arguments."),
        (&["more::of_known", "1"], "more::of_known takes `k: Known`, and the code can't test whether the arguments make one: the field `one`: "),
        (&["more::known", "1,2"], "more::known needs a proof, `h: xs == [1]`. The command line has no way to give one, and the code can't test it."),
    ] {
        home.refuses("hello", &[&["run"], args].concat(), &[says]);
    }

    // `heather run file.hthr args...` passes trailing arguments to `fn main(args: List<Text>, ...)`.
    home.write("echo.hthr", "import std::std;
import std::world::error;
import std::world::output;
import std::world::text;
fn main(args: List<Text>, out: &mut Output) → Result<Unit, Error> {
    for a in args {
        out.write(a)?;
        out.write(b\"\\n\")?;
    }
    Ok(())
}
");
    let out = home.heather(".").env("PATH", "").args(["run", "echo.hthr", "alpha", "beta"]).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(0), &b"alpha\nbeta\n"[..], &b""[..]));

    // A project can have a program and functions for C.
    home.refuses("hello", &["run"], &["src/main.hthr: this file has no `fn main`"]);
    home.edit("hello/src/main.hthr", "import std::word;\n", "import std::word;\nimport std::world::output;\n");
    home.edit("hello/src/main.hthr", "// Both sides", "fn main(out: &mut Output) → u8 { let _ := out.send(if sum([1, 2]) = 3 { b\"three\\n\" } else { b\"no\\n\" }); 5 }\n\n// Both sides");
    let out = home.heather("hello/src").env("PATH", "").arg("run").output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(5), &b"three\n"[..], &b""[..]));
    home.refuses("hello", &["build", "--proof", "proof.hthr"], &["--proof takes one of them"]);
    // The report is about the functions for C. A script gets nothing but JSON.
    let said = home.ok("hello", &["build", "--report", "--json"]);
    // Without a word about it, costs are those of the same processor everywhere.
    assert!(said.contains(r#""processor":"golden_cove""#), "{said}");
    assert!(said.starts_with("[{\"function\":\"main::sum\"") && said.trim_end().ends_with("}]"), "{said}");
    home.ok("hello", &["build"]);
    assert_eq!(home.names("hello/target"), ["cache", "hello", "hello.h", "hello.o"]);
    assert_eq!(Command::new(home.0.join("hello/target/hello")).output().unwrap().stdout, b"three\n");
}

/// A run builds a standalone CLI runner for a function once (independent of CLI arguments) and caches it.
/// Each question in a cold build starts from what the ones before it have loaded. If this fails, a question
/// loads again what is there, or a definition brings more along: see `issues/proof-loads-what-it-mentions.md`.
/// An untestable precondition is refused immediately after reading the function, before loading CLI helpers or x86.
#[test]
fn run_loads_an_import_once() {
    let home = Home::hello("loads");
    home.write("hello/src/more.hthr", "import std::word;\nfn known(xs: List<u64>, h: xs == [1]) → u64 { 1 }\n");
    let run = |args: &[&str]| -> (bool, u64, u64) {
        let (ok, _) = home.output("hello", &[&["run", "--profile", "run.json"], args].concat());
        let profile: serde_json::Value = serde_json::from_str(&home.read("hello/run.json")).unwrap();
        let main = profile["jobs"].as_array().unwrap().iter().find(|job| job["kind"] == "main").unwrap();
        let count = |name: &str, detail: &str| main["phases"].as_array().unwrap().iter()
            .find(|p| p[0] == name && p[1] == detail).map_or(0, |p| p[2].as_u64().unwrap());
        (ok, count("load imports", ""), count("kernel", "imports"))
    };
    let (ok, questions, all) = run(&["main::sum", "10,20,12"]);
    assert!(ok && questions <= 20, "{questions} questions");
    assert!(all < 25_000, "{all} imports for the kernel");
    // An untestable precondition is refused after routine discovery, reading the function, and checking its guard — before CLI helpers or x86.
    let (ok, questions, some) = run(&["more::known", "1,2"]);
    assert!(!ok && questions == 3, "{questions} questions");
    assert!(some < 10_000 && some < all, "{some} imports for the kernel (full build: {all})");
    // Without `--profile`, the compiled runner is cached per function across different valid and invalid arguments.
    assert_eq!(home.ok("hello", &["run", "main::sum", "10,20,12"]), "42\n");
    assert_eq!(home.ok("hello", &["run", "main::sum", "[1, 2]"]), "3\n");
    home.refuses("hello", &["run", "main::sum", "ten"], &["`ten` is not a list such as 10,20,12"]);
    home.refuses("hello", &["run", "main::sum"], &["main::sum takes a list such as 10,20,12. You gave nothing."]);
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
        { home.edit("hello/src/main.hthr", "so_far + x;", "so_far + x + 1;"); round() },
        { home.edit("hello/src/main.hthr", "so_far + x + 1;", "so_far + x;"); round() },
    ];
    child.kill().unwrap();
    child.wait().unwrap();
    let passed = rounds.each_ref().map(|r| r.as_ref().map(|text| text.contains("checked 4 declarations")));
    assert_eq!(passed, [Some(true), Some(false), Some(true)], "{rounds:?}");
}
