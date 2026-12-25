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
