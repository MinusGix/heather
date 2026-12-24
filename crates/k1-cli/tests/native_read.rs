//! What a user of `by read` sees for a function that has no code. The functions
//! that do have code are in `lib/native/examples`.
use std::{fs, path::{Path, PathBuf}, process::Command, thread};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
const IMPORTS: &str = "import std::word;\nimport native::native;\nimport native::forms;\n";

fn binary() -> PathBuf { env!("CARGO_BIN_EXE_heather").into() }

fn check_file(dir: &Path, name: &str, source: &str) -> (bool, String) {
    let file = dir.join(format!("{name}.hthr"));
    fs::write(&file, format!("{IMPORTS}{source}\n")).unwrap();
    let out = Command::new(binary()).args(["check", "--deny-axioms", "--root"]).arg(format!("{ROOT}/lib"))
        .arg("--cache").arg(format!("{ROOT}/target/k1-cache")).arg(&file).output().unwrap();
    (out.status.success(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
}

/// Check these sources, and give the output for each. The library is checked
/// first, so that they find it in the cache.
fn check(test: &str, sources: &[String]) -> Vec<(bool, String)> {
    let dir = std::env::temp_dir().join(format!("heather-native-read-{}-{test}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let library = check_file(&dir, "library", "");
    let mut out = vec![];
    for (k, some) in sources.chunks(4).enumerate() {
        thread::scope(|scope| {
            let dir = &dir;
            let runs: Vec<_> = some.iter().enumerate().map(|(i, s)| scope.spawn(move || check_file(dir, &format!("f{k}_{i}"), s))).collect();
            out.extend(runs.into_iter().map(|run| run.join().unwrap()));
        });
    }
    fs::remove_dir_all(&dir).unwrap();
    assert!(library.0, "{}", library.1);
    out
}

/// Each function `f`, with the expression that the message has to name and why.
const REFUSED: &[(&str, &str, &str)] = &[
    // Results that the code would leave out. Without a check these are accepted,
    // and the theorem says nothing.
    ("fn f(n: Nat) → Nat { n }", "Nat", "no register or buffer holds it"),
    ("fn f(x: BitVec(24)) → BitVec(24) { x }", "BitVec(24)", "no register or buffer holds it"),
    ("fn f(n: Nat, x: BitVec(n)) → BitVec(n) { x }", "BitVec(arg1)", "no register or buffer holds it"),
    ("fn f(x: BitVec(8), xs: List<List<BitVec(8)>>) → Pair<BitVec(8), List<List<BitVec(8)>>> { Pair::mk(x, xs) }", "List<List<BitVec(8)>>", "no register or buffer holds it"),
    ("fn f(x: BitVec(8), n: Nat) → Option<Pair<Nat, BitVec(8)>> { Some(Pair::mk(n, x)) }", "Nat", "no register or buffer holds it"),
    ("fn f(x: BitVec(8), g: BitVec(8) → BitVec(8)) → Pair<BitVec(8), BitVec(8) → BitVec(8)> { Pair::mk(x, g) }", "BitVec(8) -> BitVec(8)", "no register or buffer holds it"),
    // Values that are not there at run time.
    ("fn f(n: Nat, x: BitVec(8)) → BitVec(8) {\n    match n {\n        Zero => x,\n        Succ(_) => BitVec::add(x, x)\n    }\n}", "arg1", "this is a match on a number, which no word holds"),
    ("fn f(xs: List<BitVec(8)>, i: Nat, h: i < len(xs)) → BitVec(8) { at(xs, i, h) }", "arg2", "no word holds this number"),
    ("fn f(xs: List<u8>, i: Nat, h: i < len(xs)) → u8 { xs[i] }", "arg2", "no word holds this number"),
    ("fn f(n: Nat, x: u8) → u8 {\n    let mut t = 0;\n    for i in n { t := t + x; }\n    t\n}", "arg1", "no word holds this number"),
    ("fn f(x: Option<BitVec(8)>) → BitVec(8) {\n    match x {\n        None => BitVec::zero(),\n        Some(y) => y\n    }\n}", "arg1", "A choice between constructors can't be passed or stored"),
    ("fn f(g: BitVec(8) → BitVec(8), x: BitVec(8)) → BitVec(8) { g(x) }", "arg1(arg2)", "the function that is called here isn't known"),
    // Buffers and words are read whole.
    ("fn f(xs: List<BitVec(8)>) → BitVec(8) {\n    match xs {\n        Nil => BitVec::zero(),\n        Cons(x, _) with (rest) => BitVec::add(x, rest)\n    }\n}", "arg1", "Use a loop over its places"),
    ("fn f(x: BitVec(8), xs: List<BitVec(8)>) → List<BitVec(8)> { Cons(x, xs) }", "Cons(arg1, arg2)", "one piece at a time"),
    ("fn f(x: BitVec(24)) → Bool { BitVec::eq_bit(x, x) }", "24", "a word of this width has no register"),
];

/// Goals that aren't a function to read, and what the message says.
const GOALS: &[(&str, &str)] = &[
    ("theorem t: 0 == 0 { by read }", "`read` proves `Native(f)` for a function `f`"),
    ("fn t → Native(|x: BitVec(8)| x) { by read }", "it has no name. Define the function first"),
    ("fn f(x: BitVec(8)) → BitVec(8) { x }\nfn t → Native(f) { by read(f) }", "`read` takes no arguments"),
];

/// A `rule theorem` that can't be a rule for the optimizer, and what the message says.
const RULES: &[(&str, &str)] = &[
    // It isn't true.
    ("rule theorem t(x, y: BitVec(64)): x - y == y - x { by bv_decide }", "bv_decide: the goal can be false"),
    // It is true, and the compiler can't use it.
    ("rule theorem t(x: BitVec(64)): x & 255 < 256 { by bv_decide }", "a rule is a theorem that ends in `l == r`"),
    ("rule theorem t(x, y: BitVec(64)): x - x == y - y { by bv_decide }", "the left side of this rule doesn't mention `y`"),
    ("rule theorem t(x: BitVec(64)): x == x + 0 { by bv_decide }", "the left side of a rule is an operation on something"),
    ("rule theorem t(x: BitVec(64)): x + 0 == (if x < 5 { x } else { x }) { by bv_decide }", "a side of this rule has an `if`, a `match` or a loop"),
    ("rule theorem t(xs: List<u8>): len(xs) == len(xs) { Refl() }", "a variable of a rule is a word or a bit"),
    ("rule theorem t(x: BitVec(64), k: Nat): x << k == x << k { Refl() }", "A width comes before all of those"),
    ("rule theorem t(x, y: BitVec(64), h: Native::Constant(x + y)): x + y == y + x { by bv_decide }", "`Constant` takes a variable of the rule"),
    ("rule theorem t({ n: Nat }, x: BitVec(n), h: n < 8): x + x == x + x { Refl() }", "no widths fulfill the conditions of this rule"),
];

/// Names that the compiler's own library has too.
const OWN_NAMES: &str = "struct Left { push: u8 }
fn left(x: u8) → u8 { x + 1 }
fn before(x: Left, Tree: u8) → u8 { left(x.push) + Tree }
fn before_native → Native(before) { by read }";

#[test]
fn the_names_of_the_compiler_are_free() {
    let (ok, text) = check("names", &[OWN_NAMES.to_owned()]).remove(0);
    assert!(ok, "{text}");
}

#[test]
fn what_has_no_code_is_refused_with_the_expression_at_fault() {
    // Each problem, with the start of its message and the reason in it.
    let mut cases: Vec<_> = REFUSED.iter().map(|(f, at, why)| {
        (format!("{f}\n\nfn f_native → Native(f) {{ by read }}"), format!("`read` can't make code for `{at}`: "), *why)
    }).collect();
    cases.extend(GOALS.iter().map(|(goal, why)| (goal.to_string(), String::new(), *why)));
    let sources: Vec<_> = cases.iter().map(|c| c.0.clone()).collect();
    let wrong: Vec<_> = cases.iter().zip(check("refused", &sources))
        .filter(|((_, start, why), (ok, text))| *ok || !text.contains(start) || !text.contains(why))
        .map(|((source, start, why), (_, text))| format!("{source}\nexpected `{start}` … `{why}` in\n{text}")).collect();
    assert!(wrong.is_empty(), "{} of {}:\n\n{}", wrong.len(), cases.len(), wrong.join("\n\n"));
}

#[test]
fn what_can_not_be_a_rule_is_refused_where_it_is_stated() {
    let mut sources: Vec<_> = RULES.iter().map(|(rule, _)| format!("import std::tactic::bv_decide;\nimport native::optimize::rules;\n\n{rule}")).collect();
    sources.push("import std::tactic::bv_decide;\n\nrule theorem t(x: BitVec(64)): x + 0 == x { by bv_decide }".into());
    let whys = RULES.iter().map(|r| r.1).chain(["a `rule theorem` needs `import native::optimize::rules;`"]);
    let wrong: Vec<_> = sources.iter().zip(whys).zip(check("rules", &sources)).filter(|((_, why), (ok, text))| *ok || !text.contains(why))
        .map(|((source, why), (_, text))| format!("{source}\nexpected `{why}` in\n{text}")).collect();
    assert!(wrong.is_empty(), "{} of {}:\n\n{}", wrong.len(), sources.len(), wrong.join("\n\n"));
}
