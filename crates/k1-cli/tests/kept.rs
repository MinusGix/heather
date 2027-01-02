//! What loops keep, where a proof needs it, and what the messages say about it.
//! Section 11 of `docs/tactics/proofs-that-follow-the-program-design.md` explains it.
mod programs;
use programs::check;

#[test]
fn loops_keep_what_their_proofs_need() {
    let (ok, text) = check("kept", &[include_str!("kept.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// A bounds proof depends on both words of the state. Copying the proof
/// at each read used up 40 million steps in `place_fits` and 250 million
/// in the generated equation. Check the entire module at the CLI default.
#[test]
fn a_word_search_shares_its_index_proof() {
    use heather_k1_modules::{build_files, files, reference_where};
    use std::path::Path;

    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap();
    let entry = root.join("crates/k1-cli/tests/kept_word.hthr");
    let sources = files::discover_all(&[&entry], &root.join("lib")).unwrap();
    let module = &sources.iter().find(|s| s.path == entry).unwrap().name;
    let build = build_files(&root.join("target/k1-cache"), &sources).unwrap();
    let linked = build.link(build.batches.iter().flatten().map(String::as_str)).unwrap();
    let here = |id: u32| &linked.symbols[id as usize].module == module;
    for name in ["place_fits", "place::loop_eq"] {
        assert!(linked.symbols.iter().any(|s| &s.module == module && s.name == name));
    }
    let report = reference_where(&linked.decls, 100_000_000, here).unwrap();
    let unfinished: Vec<_> = report.unfinished.iter().chain(&report.dependent)
        .filter(|&&id| here(id)).map(|&id| &linked.symbols[id as usize].name).collect();
    assert!(unfinished.is_empty(), "{unfinished:?}");
}

/// The search of `kept.hthr`, with another line before the test and another end.
macro_rules! SEARCH { ($before:literal, $high:literal) => { concat!("fn search(xs: List<u32>, key: u32) → ℕ {
    let mut lo := 0;
    let mut hi := xs.len();
    while lo < hi {
        let m := (lo + hi) / 2;
        ", $before, "
        if xs[m] < key { lo := m + 1; } else { hi := ", $high, "; }
    }
    lo
}
") } }

/// Each source, and everything its message has to say, or after `!` must not.
const REFUSED: &[(&str, &[&str])] = &[
    // At a goal in the loop, all that it keeps. The variables have their names.
    (SEARCH!("have low: m < hi := ?here;", "m"),
        &["unsolved hole `?here`\n", "\ngoal: (lo + hi) / 2 < hi\n", "\n  the loop keeps: lo <= hi ∧ hi <= xs.len()\n"]),
    // In a proof about the loop, only what the program needs, and nothing of how it's stored.
    (concat!(SEARCH!("", "m"), "theorem t(xs: List<u32>, key: u32): search(xs, key) <= 7 {
            rw(search);
            apply Loop::keeps(search::loop(xs, key), λ now => now.lo <= now.hi);
            ?round := λ now more so_far => { ?goal };
        }"),
        &["\n  ?end: (x: (lo: Nat, hi: Nat)) -> ¬(x.lo < x.hi) -> x.lo <= x.hi -> x.lo <= 7\n",
          "\n  now: (lo: Nat, hi: Nat), and the loop keeps now.hi <= xs.len()\n", "\n  more: now.lo < now.hi\n"]),
    // A start that doesn't have it.
    (concat!(SEARCH!("", "m"), "theorem t(xs: List<u32>, key: u32): Loop::run(search::loop(xs, key), (0, xs.len() + 1)) = (0, 0) { ?p }"),
        &["the loop keeps `xs.len() + 1 <= xs.len()`, so this has to be true here: counterexample to "]),
    // The place is wrong, whatever the loop keeps.
    ("fn next(xs: List<u32>, key: u32) → ℕ {
        let mut lo := 0;
        let mut hi := xs.len();
        while lo < hi {
            let m := (lo + hi) / 2;
            if xs[m + 1] < key { lo := m + 1; } else { hi := m; }
        }
        lo
    }", &["this position is in range: counterexample to (lo + hi) / 2 + 1 < xs.len() ["]),
    // It is true at the start, and a round doesn't keep it.
    ("fn up(xs: List<u32>) → u32 {
        let mut k := xs.len();
        let mut s: u32 := 0;
        for i in xs {
            if 0 < k { s := s + xs[k - 1]; }
            k := k + 1;
        }
        s
    }", &["counterexample to k - 1 < xs.len() [", "\nIt would follow if each round of the loop kept `k <= xs.len()`, which is true at the start"]),
    ("fn wanders(xs: List<u64>, n: u64, fits: n.to_nat() <= xs.len()) → u64 {
        let mut lo: u64 := 0;
        let mut hi: u64 := n;
        while lo < n {
            if 0 < hi && xs[hi - 1] = 0 { return lo; }
            hi := xs[lo];
            lo := lo + 1;
        }
        lo
    }", &["this position is in range: counterexample to ", "\nIt would follow if each round of the loop kept `hi <= n`, which is true at the start"]),
    // `count <= i` would be right, and isn't found. That `count <= 0` isn't kept is nothing to tell.
    ("fn positive(xs: List<u32>, n: u64, fits: n.to_nat() <= xs.len()) → List<u32> {
        let mut out := Buffer::mk(xs, fits);
        let mut count: u64 := 0;
        for i in n { if xs[i] != 0 { out[count] := xs[i]; count := count + 1; } }
        out.items
    }", &["counterexample to count.to_nat() < n.to_nat() [", "!It would follow"]),
    // Two at a time can go one past `n`.
    ("fn last_byte(xs: List<u8>, n, from: u64, fits: n.to_nat() <= xs.len()) → u8 {
        let mut i := from;
        while i < n && i < 1000 { i := i + 2; }
        if from < i { xs[i - 1] } else { 0 }
    }", &["counterexample to (i - 1).to_nat() < xs.len() [", "\nIt would follow if each round of the loop kept `i.to_nat() <= from.to_nat().max(n.to_nat())`, which is true at the start"]),
    // After a loop, its variables have their names too.
    ("fn past(xs: List<u32>) → u32 {
        let mut i := 0;
        while i < xs.len() { i := i + 1; }
        xs[i]
    }", &["this position is in range: counterexample to i < xs.len() [xs.len() = 0, i = 0]\n"]),
    // Something else that is wrong is what the message is about.
    (concat!(SEARCH!("", "m"), "fn both(xs: List<u32>) → u32 {
        let mut k := xs.len();
        let mut s: u32 := 0;
        while 0 < k { k := k - 1; s := s + xs[k]; }
        s + true
    }"), &["type mismatch", "\n        s + true\n            ^^^^\n"]),
];

#[test]
fn messages_say_what_a_loop_keeps() {
    let imports = "import std::std;\nimport std::word;\nimport std::loop;\nimport std::data::list::buffer;\n";
    let sources: Vec<_> = REFUSED.iter().map(|(source, _)| format!("{imports}{source}\n")).collect();
    let mut wrong = vec![];
    for ((source, whys), (ok, text)) in REFUSED.iter().zip(check("kept-refused", &sources)) {
        let missing: Vec<_> = whys.iter().filter(|why| ok || why.strip_prefix('!').map_or_else(|| !text.contains(**why), |not| text.contains(not))).collect();
        if !missing.is_empty() { wrong.push(format!("{source}\nexpected {missing:?} in\n{text}")) }
    }
    assert!(wrong.is_empty(), "{} of {}:\n\n{}", wrong.len(), REFUSED.len(), wrong.join("\n\n"));
}
