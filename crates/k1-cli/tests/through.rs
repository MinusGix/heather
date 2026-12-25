//! `by through`: a program with a `RawVec` in the place of each `Vec` does the same.
mod programs;
use programs::check;

const PROGRAMS: &str = include_str!("through.hthr");

/// The program that is compiled: the same text about the other vector.
fn with_room(text: &str) -> String {
    text.split_inclusive(|c: char| !c.is_alphanumeric() && c != '_').map(|word| if word.trim_end_matches(|c: char| !c.is_alphanumeric()) == "Vec" { format!("Raw{word}") } else { word.to_owned() }).collect()
}

/// Both programs, and that they do the same. `changed` is what the second one gets for its text.
fn both(imports: &str, programs: &str, theorems: &[(String, String, String)], changed: impl Fn(String) -> String) -> String {
    let theorems: String = theorems.iter().map(|(name, params, args)| format!("theorem {name}{params}: raw::{name}::main{args} = plain::{name}::main{args} {{ by through }}\n\n")).collect();
    format!("{imports}import std::memory::vec::raw;\nimport std::memory::vec::through;\n\nnamespace plain {{\n{programs}\n}}\n\nnamespace raw {{\n{}\n}}\n\n{theorems}", changed(with_room(programs)))
}

#[test]
fn a_program_does_the_same_with_room() {
    let (imports, programs) = PROGRAMS.split_at(PROGRAMS.find("\n\n").unwrap());
    let theorems: Vec<_> = programs.lines().filter_map(|line| line.strip_prefix("// theorem ")).map(|line| {
        let (head, args) = line.split_once(": main").unwrap();
        let (name, params) = head.split_at(head.find('(').unwrap());
        (name.to_owned(), params.to_owned(), args.to_owned())
    }).collect();
    assert!(theorems.len() > 10);
    let (ok, text) = check("through", &[both(imports, programs, &theorems, |raw| raw)]).remove(0);
    assert!(ok, "{text}");
}

/// Programs that differ are refused where they do, and so is what the tactic doesn't know.
#[test]
fn another_program_is_refused_where_it_differs() {
    let imports = "import std::word;\nimport std::memory::vec;\n";
    let cases = [
        ("fn main(x, y: u64) → u64 {\n let mut v := Vec::new<u64>();\n v.push(x);\n if some: 0 < v.len() { v[0] } else { 7 }\n}", "(x, y: u64)", "(x, y)", ("push(x)", "push(y)"), "with room: y\n  as written: x"),
        ("fn main(x: u64) → ℕ {\n let mut v := Vec::new<u64>();\n v.push(x);\n v.len()\n}", "(x: u64)", "(x)", ("v.len()", "v.len() + 1"), "these don't go together"),
        ("fn main(xs: List<u64>) → ℕ {\n let mut v := Vec::new<u64>();\n for x in xs { v.push(x); }\n v.len()\n}", "(xs: List<u64>)", "(xs)", ("for x in xs { v.push(x); }", "for i in xs.len() { v.push(0); }"), "these loops have another form"),
        // Not yet. docs/native/push-to-memory.md has the list.
        ("struct Kept { v: Vec<u64>, some: 0 < v.len() }\nfn main(x: u64) → ℕ {\n let mut v := Vec::new<u64>();\n v.push(x);\n let mut n := 0;\n if h: 0 < v.len() { let mut k := Kept { v: v, some: h }; for i in 3 { k := Kept { v: k.v, some: k.some }; } n := k.v.len(); }\n n\n}", "(x: u64)", "(x)", ("", ""), "a struct with a proof about its vector isn't supported yet"),
        ("inductive State { Empty, Full(v: Vec<u64>) }\nfn main(xs: List<u64>) → ℕ {\n let mut s := State::Empty;\n for x in xs { s := Full(Vec::new<u64>()); }\n match s { Empty => 0, Full(v) => v.len() }\n}", "(xs: List<u64>)", "(xs)", ("", ""), "a type with cases, `raw::p::State`, isn't supported yet"),
        ("fn main(n: ℕ) → ℕ {\n let mut v := Vec::new<u64>();\n let mut i := n;\n while 0 < i decreasing i { if v.len() = 3 { break; } v.push(1); i := i - 1; }\n v.len()\n}", "(n: ℕ)", "(n)", ("", ""), "this loop has no form that is known"),
    ];
    let sources: Vec<_> = cases.iter().map(|(text, params, args, (old, new), _)| {
        both(imports, &format!("namespace p {{\n{text}\n}}"), &[("p".into(), (*params).into(), (*args).into())], |raw| if old.is_empty() { raw } else { raw.replace(old, new) })
    }).collect();
    for ((text, .., why), (ok, said)) in cases.iter().zip(check("through-refused", &sources)) {
        assert!(!ok && said.contains(why), "{text}\nexpected `{why}` in\n{said}")
    }
}

/// The programs of `through.hthr` that the compiler can read with a `RawVec` in the place of each `Vec`: the code computes
/// `main`, or it asks for more memory than there can be. What stands beside the name is what is read instead of `main`, where
/// that has a number in ℕ on its outside.
const READ: &[(&str, &str)] = &[
    ("squares", ""),
    ("words", "(n: u64) → u64 { BitVec::ofNat(main(n)) }"),
    ("written", ""),
    ("last_item", ""),
    ("cut", "(xs: List<u64>, i: u64) → Option<u64> { main(xs, i.toNat()) }"),
    ("until_zero", "(xs: List<u64>) → u64 { BitVec::ofNat(main(xs)) }"),
    ("failing", ""),
    ("nested", ""),
    ("last_first", ""),
    // The arguments of a program are texts on the stack, and `heather build` hands them over like this.
    ("arguments", "(from: u64, stack: List<u8>, out: &mut Output) → Result<Unit, Error> { main(arguments(from, stack), &mut out) }"),
];

/// Those that it can't read yet, and why. All have a number in ℕ that no word is known to hold (question 107).
const NOT_READ: &[(&str, &str, &str)] = &[
    ("two", "(xs: List<u64>) → u64 { let (a, b) := main(xs); BitVec::ofNat(a + b) }", "no word holds this number"),
    ("counted_down", "(n: u64) → u64 { BitVec::ofNat(main(n.toNat())) }", "a loop changes this number, or it comes in a pair, and nothing says how large it gets"),
    ("maybe", "(xs: List<u64>) → u64 { BitVec::ofNat(main(xs)) }", "no word holds this number"),
    ("sort", "", "a loop changes this number, or it comes in a pair, and nothing says how large it gets"),
];

#[test]
fn a_program_with_room_is_read() {
    let (imports, programs) = PROGRAMS.split_at(PROGRAMS.find("\n\n").unwrap());
    let raw = with_room(programs);
    let natives = ["native::native", "native::asking", "native::forms", "native::slots", "native::lent", "native::sending", "native::arguments"].map(|m| format!("import {m};\n")).concat();
    // Each program alone, so that each says what is wrong with it.
    let source = |(name, start): (&str, &str)| {
        let at = raw.find(&format!("namespace {name} {{")).unwrap();
        let program = &raw[at..at + raw[at..].find("\n}").unwrap()];
        let (start, f) = if start.is_empty() { (String::new(), "main") } else { (format!("\n    fn start{start}\n"), "start") };
        format!("{imports}\nimport std::memory::slots;\n{natives}\n{program}\n{start}}}\n\nfn {name}::native → Native::Asking({name}::{f}) {{ by read }}\n")
    };
    let sources: Vec<_> = READ.iter().copied().chain(NOT_READ.iter().map(|&(name, start, _)| (name, start))).map(source).collect();
    let said = check("read", &sources);
    for ((name, _), (ok, text)) in READ.iter().zip(&said) { assert!(ok, "{name}:\n{text}") }
    for ((name, _, why), (ok, text)) in NOT_READ.iter().zip(&said[READ.len()..]) { assert!(!ok && text.contains(why), "{name}: expected `{why}` in\n{text}") }
}
