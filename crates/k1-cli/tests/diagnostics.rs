//! What a user sees when a file does not check, with library imports in scope.
use std::{fs, path::PathBuf, process::Command};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

fn binary() -> PathBuf {
    let exe = std::env::current_exe().unwrap();
    exe.ancestors().nth(2).unwrap().join(format!("heather{}", std::env::consts::EXE_SUFFIX))
}

struct Dir(PathBuf);
impl Dir {
    fn new(name: &str) -> Self {
        let path = std::env::temp_dir().join(format!("heather-diagnostics-{}-{name}", std::process::id()));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn write(&self, name: &str, source: &str) { fs::write(self.0.join(name), source).unwrap() }

    /// Output of a check run from this directory, and whether it passed.
    fn check(&self, args: &[&str]) -> (bool, String) {
        let out = Command::new(binary()).current_dir(&self.0).arg("check").args(args).output().unwrap();
        (out.status.success(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
    }

    fn refused(&self, source: &str) -> String {
        self.write("main.hthr", source);
        let (ok, text) = self.check(&["main.hthr", "--cache", "cache"]);
        assert!(!ok, "{source}: {text}");
        text
    }
}
impl Drop for Dir {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

#[test]
fn errors_point_into_the_file_with_and_without_imports() {
    let dir = Dir::new("plain");
    dir.write("lib.hthr", "fn one -> Nat { 1 }");
    let mismatch = "fn f(b: Bool) -> Nat { b }";
    let expected = "error: type mismatch\nfn f(b: Bool) -> Nat { b }\n                       ^\nexpected: Nat\n   found: Bool\n";
    let bools = "inductive Bool { True, False }\n";
    assert_eq!(dir.refused(&format!("{bools}{mismatch}")), format!("main.hthr:2:24: {expected}"));
    let imported = dir.refused(&format!("import lib;\n{bools}{mismatch}"));
    assert_eq!(imported, format!("main.hthr:3:24: {expected}"));

    // The file at fault can be an imported one.
    dir.write("broken.hthr", "fn two -> Nat {\n    missing\n}\n");
    let text = dir.refused("import broken;\nfn f -> Nat { two }");
    assert_eq!(text, "broken.hthr:2:5: error: unknown name `missing`\n    missing\n    ^^^^^^^\n");
    let text = dir.refused("import lib;\nimport absent;");
    assert!(text.starts_with("main.hthr:2:1: error: cannot import absent ("), "{text}");
    let text = dir.refused("import std::num;");
    assert!(text.ends_with("Pass `--root lib` to import Heather's library from a checkout\n"), "{text}");
}

/// A failed proof is tried again with the arithmetic library. Whatever happens
/// to that attempt, the message is about the proof.
#[test]
fn a_mistake_in_a_proof_is_named_when_the_library_is_imported() {
    let dir = Dir::new("retry");
    dir.write("main.hthr", "import std::core;\ntheorem t(a, b: Nat): b == a { by rw(nonsense) }\n");
    let (ok, text) = dir.check(&["main.hthr", "--root", &format!("{ROOT}/lib"), "--cache", "cache"]);
    assert!(!ok, "{text}");
    assert!(text.starts_with("main.hthr:2:38: error: unknown name `nonsense`"), "{text}");
}

#[test]
fn syntax_errors_quote_the_source() {
    let dir = Dir::new("syntax");
    dir.write("lib.hthr", "");
    for (source, expected) in [
        ("fn f -> Nat { let x = }", "main.hthr:1:23: error: expected expression, found `}`"),
        ("fn f -> Nat { 0", "found the end of the file"),
        ("fn f -> Nat { 0 }\nimport lib;", "main.hthr:2:1: error: `import` must come before every declaration"),
    ] {
        let text = dir.refused(source);
        assert!(text.contains(expected), "{text}");
    }
}

#[test]
fn rejected_proofs_say_which_expression_and_why() {
    let dir = Dir::new("proofs");
    for (source, expected) in [
        ("theorem t: 2 == 3 = Refl();",
            "main.hthr:1:21: error: `Refl()` proves an equality only when both sides compute to the same value\n\
             theorem t: 2 == 3 = Refl();\n                    ^^^^^^\n goal: 2 == 3\n left: 2\nright: 3\n"),
        // The kernel rejects the whole theorem. The report names the arm.
        ("theorem t(n: Nat): n == n {\n    match n {\n        Zero => Refl(),\n        Succ(k) => t(k),\n    }\n}",
            "main.hthr:4:20: error: type mismatch\n        Succ(k) => t(k),\n                   ^^^^\nexpected: Succ(k) == Succ(k)\n   found: k == k\n"),
        ("theorem t(n: Nat, h: n == 2): 2 == n = h;",
            "main.hthr:1:40: error: type mismatch\ntheorem t(n: Nat, h: n == 2): 2 == n = h;\n                                       ^\nexpected: 2 == n\n   found: n == 2\n"),
        ("theorem t: 1 == 1 { refl }",
            "main.hthr:1:21: error: unknown name `refl`. Write `Refl()` for a proof by computation\ntheorem t: 1 == 1 { refl }\n                    ^^^^\n"),
    ] {
        assert_eq!(dir.refused(source), expected);
    }
}

#[test]
fn running_out_of_fuel_is_not_a_rejection() {
    let dir = Dir::new("fuel");
    // Doubling a unary number is cheap to state and too long to compare.
    let twice = "fn twice(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => Succ(Succ(twice(k))) } }\n\
                 fn power(n: Nat) -> Nat { match n { Zero => 1, Succ(k) => twice(power(k)) } }\n";
    let small = format!("{twice}theorem t(): power(4) == 16 = Refl();");
    dir.write("main.hthr", &small);
    let (ok, text) = dir.check(&["main.hthr"]);
    assert!(ok, "{text}");
    let wrong = dir.refused(&small.replace("== 16", "== 17"));
    assert!(wrong.contains("left: 16\nright: 17"), "{wrong}");
    // Neither the true nor the false statement is decided.
    for value in [16_777_216, 16_777_217] {
        let text = dir.refused(&format!("{twice}theorem t(): power(24) == {value} = Refl();"));
        assert!(text.starts_with("main.hthr:3:"), "{text}");
        assert!(text.contains("error: the kernel ran out of steps before it could decide this declaration. It may still be correct."), "{text}");
        assert!(!text.contains("rejected"), "{text}");
    }
}

#[test]
fn omega_and_holes_use_source_names() {
    let dir = Dir::new("omega");
    let cache = dir.0.join("cache");
    let root = format!("{ROOT}/lib");
    let run = |source: &str| {
        dir.write("main.hthr", source);
        let (ok, text) = dir.check(&["main.hthr", "--root", &root, "--cache", cache.to_str().unwrap()]);
        assert!(!ok);
        assert!(!text.contains('#'), "{text}");
        text
    };
    let text = run("import std::num;\ntheorem t(low, high: Nat, h: low <= high): high <= low = by omega;");
    assert!(text.starts_with("main.hthr:2:58: error: omega: counterexample to high <= low ["), "{text}");
    let text = run("import std::num;\ntheorem t(low, high: Nat, h: low < high): low < high + 1 = ?goal;");
    assert!(text.ends_with("goal: low < high + 1\ncontext:\n  low: Nat\n  high: Nat\n  h: low < high\n"), "{text}");
    let text = run("import std::num;\ntheorem t: 2 * 3 == 6 = Refl();");
    assert!(text.contains("goal: 2 * 3 == 6\nNat `*` does not compute here. Use `by ring`"), "{text}");
}

#[test]
fn a_bad_literal_says_what_is_wrong() {
    let dir = Dir::new("literals");
    let cache = dir.0.join("cache");
    let root = format!("{ROOT}/lib");
    for (literal, reason) in [
        (r#""a\q""#, "unknown escape in this literal"),
        (r#""\xff""#, r"`\x` above 7F is a byte and not a character: write `\u{..}`"),
        (r#""\u{D800}""#, "this code is not a character"),
        ("b'é'", r"a byte literal holds ASCII characters and `\x` escapes"),
        (r#"b"\u{41}""#, "unknown escape in this literal"),
    ] {
        dir.write("main.hthr", &format!("import std::text::string;\nimport std::data::bitvec::core;\nfn x → String {{ {literal} }}"));
        let (ok, text) = dir.check(&["main.hthr", "--root", &root, "--cache", cache.to_str().unwrap()]);
        assert!(!ok && text.starts_with(&format!("main.hthr:3:17: error: {reason}\n")), "{text}");
    }
    dir.write("main.hthr", "fn x → Unit { \"a\" }");
    let (ok, text) = dir.check(&["main.hthr", "--root", &root, "--cache", cache.to_str().unwrap()]);
    assert!(!ok && text.contains("this literal needs the library's `Char`: import std::text::string"), "{text}");
}

#[test]
fn help_covers_every_command() {
    let run = |args: &[&str]| {
        let out = Command::new(binary()).args(args).output().unwrap();
        (out.status.code(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
    };
    let (code, overview) = run(&["--help"]);
    assert_eq!(code, Some(0));
    assert_eq!(run(&["help"]), (code, overview.clone()));
    let commands: Vec<_> = overview.lines().skip_while(|l| *l != "Commands:").skip(1)
        .take_while(|l| !l.is_empty()).map(|l| l.split_whitespace().next().unwrap()).collect();
    assert!(commands.contains(&"check") && commands.contains(&"build"), "{overview}");
    for command in commands {
        let page = run(&[command, "--help"]);
        assert!(page.0 == Some(0) && page.1.contains(&format!("Usage: heather {command}")), "{page:?}");
        assert_eq!(run(&["help", command]), page);
    }
    let (code, text) = run(&["check", "--frobnicate", "x.hthr"]);
    assert!(code != Some(0) && text.contains("--frobnicate") && text.contains("heather check --help"), "{text}");
}

#[test]
fn a_measure_says_why_it_was_refused() {
    let dir = Dir::new("measure");
    let run = |source: &str| {
        dir.write("main.hthr", source);
        let (ok, text) = dir.check(&["main.hthr", "--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")]);
        assert!(!ok, "{source}: {text}");
        text
    };
    for (body, reason) in [
        // The arm without the call is the one that knows `0 < i`.
        ("if 0 < i { 0 } else { f(i - 1) }", "decreases proof failed for `f`: omega: counterexample to "),
        // The test is about something else.
        ("if i == 3 { 0 } else { f(i - 1) }", "decreases proof failed for `f`: omega: counterexample to "),
        ("if i == 3 || 5 < i || i < 2 { f(i - 1) } else { 0 }", "decreases proof failed for `f`: omega: counterexample to "),
        ("let g = f; 0", "recursive reference to `f` must be directly called"),
        ("if i != 0 { f() } else { 0 }", "recursive call to `f` is missing the argument `i`"),
    ] {
        let text = run(&format!("import std::core;\nfn f(i: Nat) → Nat decreases i {{ {body} }}"));
        assert!(text.starts_with("main.hthr:2:") && text.contains(reason), "{body}: {text}");
    }
    let text = run("import std::core;\naxiom P: Sort;\nfn f(i: Nat) → Nat decreases i { if P { f(i - 1) } else { 0 } }");
    assert!(text.contains("this proposition has no `Decide` instance, so it can't be tested: P"), "{text}");
    dir.write("bare.hthr", "fn f(i: Nat) → Nat decreases i { if 0 < i { f(i - 1) } else { 0 } }");
    let text = dir.check(&["bare.hthr", "--cache", "cache"]);
    assert!(!text.0 && text.1.contains("Add `import std::core;`"), "{}", text.1);
}

#[test]
fn loops_compute_and_have_equations() {
    let dir = Dir::new("loops");
    dir.write("main.hthr", include_str!("loops.hthr"));
    let (ok, text) = dir.check(&["main.hthr", "--deny-axioms", "--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")]);
    assert!(ok, "{text}");
}

#[test]
fn a_loop_says_why_it_was_refused() {
    let dir = Dir::new("loop");
    let library = [&format!("{ROOT}/lib"), &format!("{ROOT}/target/k1-cache")];
    let run = |source: &str| {
        dir.write("main.hthr", source);
        let (ok, text) = dir.check(&["main.hthr", "--root", library[0], "--cache", library[1]]);
        assert!(!ok, "{source}: {text}");
        text
    };
    for (body, reason) in [
        // The measure goes up, or the test doesn't bound it.
        ("while x != 0 decreasing x { x = Succ(x); }", "while decrease proof failed: omega: counterexample to "),
        ("while x == 3 decreasing y { x = x - 1; }", "while decrease proof failed: omega: counterexample to "),
        // One arm leaves the measure as it was.
        ("while 0 < x decreasing x { if y == 0 { x = x - 1; } else { y = 0; } }", "while decrease proof failed: omega: counterexample to "),
        ("while 0 < x { x = x - 1; }", "K1 requires a bound, fuel or decreasing measure for while."),
        ("while f(x) decreasing x { x = x - 1; }", "no `Decide` instance"),
        ("for i in 3 { i = 1; }", "local var"),
        ("for i in true { x = i; }", "expected List"),
        ("for i in 2 { let wrong: i == 0 = Refl(); }", "`Refl()` proves an equality only when both sides compute to the same value"),
    ] {
        let source = format!("import std::core;\naxiom f(n: Nat): Sort;\nfn g(a, b: Nat) → Nat {{\n    var x = a; var y = b;\n    {body}\n    x\n}}");
        let text = run(&source);
        assert!(text.starts_with("main.hthr:5:") && text.contains(reason), "{body}: {text}");
    }
    // A loop in a function with a measure.
    for (body, reason) in [
        ("while f > 0 decreasing x { x = x - 1; }", "recursive reference to `f` must be directly called"),
        ("while x > 0 decreasing f { x = x - 1; }", "recursive reference to `f` must be directly called"),
        ("while x > 0 decreasing x { x = f; }", "recursive reference to `f` must be directly called"),
        ("for f in f { x = f; }", "recursive reference to `f` must be directly called"),
        ("for i in n { x = f(i); }", "this loop calls `f` with a value that changes in the loop, so the equation `f_eq` can't be proved."),
        ("for i in n { x = f(n); }", "decreases proof failed for `f`: omega: counterexample to "),
    ] {
        let text = run(&format!("import std::core;\nfn f(n: Nat) → Nat decreases n {{ var x = n; {body} x }}"));
        assert!(text.starts_with("main.hthr:2:") && text.contains(reason), "{body}: {text}");
    }
    let text = run("import std::core;\nnamespace f { fn loop() → Nat { 0 } }\nfn f(n: Nat) → Nat { for i in n { } n }");
    assert!(text.contains("main.hthr:3:") && text.contains("the loop here is declared as `f::loop`, but this module already declares that name"), "{text}");
    dir.write("bare.hthr", "fn f(n: Nat) → Nat { var x = 0; for i in n { x = i; } x }");
    let text = dir.check(&["bare.hthr", "--cache", "cache"]);
    assert!(!text.0 && text.1.contains("Add `import std::"), "{}", text.1);
}

#[test]
fn ownership_words_are_refused() {
    let dir = Dir::new("ownership");
    let run = |source: &str| {
        dir.write("main.hthr", source);
        dir.check(&["main.hthr", "--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")])
    };
    let twice = |word: &str| run(&format!(
        "import std::core;\nimport std::data::list::core;\n{word}fn twice(xs: List<Nat>) → Pair<List<Nat>, List<Nat>> {{ MkPair(xs, xs) }}"));
    for word in ["owned", "runtime"] {
        let (ok, text) = twice(&format!("{word} "));
        assert!(!ok && text.starts_with(&format!("main.hthr:3:1: error: `{word} fn` is not supported: ownership is not checked yet. Write `fn`")), "{text}");
        // Also with a measure, and in a namespace.
        let (ok, text) = run(&format!("namespace A {{\n{word} fn f(n: Nat) → Nat decreases n {{ match n {{ Zero => 0, Succ(k) => f(k) }} }}\n}}"));
        assert!(!ok && text.starts_with(&format!("main.hthr:2:1: error: `{word} fn` is not supported")), "{text}");
    }
    let (ok, text) = twice("");
    assert!(ok, "{text}");
}

/// Goals look like the source they came from. The left column of the table in
/// `docs/elaborator/small-elaborator-design.md` §5 is what they looked like.
#[test]
fn goals_print_as_source() {
    let dir = Dir::new("goals");
    let shows = |params: &str, statement: &str, goal: &str| {
        dir.write("main.hthr", &format!("import std::core;\nimport std::num::nat;\nimport std::data::list::list;\nimport std::text::string;
            struct App {{ log: Nat, out: Nat }}
            fn twice(a: App) -> App {{ a with {{ log = a.log + a.log }} }}
            fn sum(n: Nat) -> Nat {{ let mut t = 0; let mut i = 0; while i < n decreases n - i {{ t = t + i; i = i + 1; }} t }}
            theorem t({params}): {statement} {{ ?goal }}"));
        let (ok, text) = dir.check(&["main.hthr", "--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")]);
        assert!(!ok, "{text}");
        let shown = text.lines().find_map(|line| line.strip_prefix("goal: ")).unwrap_or_else(|| panic!("{statement}: {text}"));
        assert_eq!(shown, goal, "{statement}");
    };
    // Each is written as it should be shown, except where a goal says more.
    for (params, statement) in [
        ("a: App", "twice(a).log == 7"),
        ("a: App", "(a with { log = 3 }).out == a.out"),
        ("n: Nat", "(if n < 3 { 1 } else { 2 }) == 1"),
        ("a, b: Nat", r#"(if a == b && !(a <= b) { "x" } else { "y" }) == "x""#),
        ("n: Nat", "(match n { 0 => 1, Succ(k) with (ih) => ih + k }) == n"),
        ("s: String", r#"s == "Hi""#),
        ("s: String", r#"s == "a\n\"b\"" -> 'x' == '\''"#),
        ("n, i, t: Nat", "Loop::run(sum::loop(n), (t, i)) == Loop::run(sum::loop(n), (i, t))"),
        ("xs: List<Nat>", "append([1, 2, 3], xs) == Nil"),
        ("a, b: Nat", "(a, b) == (b, a)"),
        ("P: Nat -> Type, Q: Nat -> Type", "(P(3) ↔ Q(3)) -> (∃ x: Nat, P(x)) -> 1 != 2"),
        ("a, b, c: Nat", "a * (b + c) - 1 <= a - (b - c)"),
        ("b: Bool", "(if false { 1 } else { 2 }) == 1"),
    ] { shows(params, statement, statement) }
    shows("xs: List<Nat>", "(match xs { Nil => 0, Cons(x, r) => x }) == 0", "(match xs { Nil => 0, Cons(x, _) => x }) == 0");
    shows("n: Nat", "(|x: Nat| x + 1) == (|x: Nat| 1 + x)", "(|x: Nat| x + 1) == (|x| 1 + x)");
    // A cut is visible.
    let long = (100..400).map(|n| n.to_string()).collect::<Vec<_>>().join(", ");
    shows("xs: List<Nat>", &format!("xs == [{long}]"), "xs == [100, 101, 102, 103, 104, 105, 106, 107, …]");
}

/// Terms that differ only in a hidden argument are printed with it.
#[test]
fn what_differs_is_shown() {
    let dir = Dir::new("differs");
    let same = "inductive Tag<A> { Mark }\nfn weigh<A>(x: Tag<A>) -> Nat { 0 }\ninductive Bool { True, False }\n";
    let text = dir.refused(&format!("{same}fn f -> weigh::<Nat>(Mark) == weigh::<Bool>(Mark) {{ ?goal }}"));
    assert!(text.contains("goal: weigh(Mark<Nat>) == weigh(Mark<Bool>)\n"), "{text}");
    let text = dir.refused("inductive Bool { True, False }\naxiom size<A>: Nat;\naxiom P(n: Nat): Type;\naxiom p: P(size<Nat>);\nfn f -> P(size<Bool>) { p }");
    assert!(text.contains("expected: P(size<Bool>)\n   found: P(size<Nat>)\n"), "{text}");
}

/// Two variables with one name can't be told apart by it.
#[test]
fn a_hidden_name_is_marked() {
    let dir = Dir::new("hidden");
    let text = dir.refused("fn f(n: Nat, p: Id(Nat, n, 0)) -> Id(Nat, n, 0) { let n = p; ?goal }");
    assert!(text.ends_with("goal: n✝ == 0\ncontext:\n  n✝: Nat\n  p: n✝ == 0\n  n: n✝ == 0\n"), "{text}");
    // One that nothing shown is about is left out.
    let text = dir.refused("fn f(n: Nat) -> Nat { let n = 1; ?goal }");
    assert!(text.ends_with("goal: Nat\ncontext:\n  n: Nat\n"), "{text}");
}
