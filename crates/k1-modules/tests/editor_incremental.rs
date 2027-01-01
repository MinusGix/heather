//! Step 2 incremental checking tests:
//! - Randomized edit-vs-fresh equivalence fuzzing on real files of `lib/`
//!   (prints the exact seed on any mismatch; override with `HEATHER_EDITOR_FUZZ_SEED`).
//! - Proof-only edit short-circuit and checkpoint reuse.
//! - What a stopped check says, via `CheckControl::superseded`.
#![forbid(unsafe_code)]

use heather_k1_modules::editor::{CheckControl, EditorSession, check_document};
use heather_k1_modules::files::Roots;
use heather_syntax_v2::{Item, parse_file};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::Ordering::Relaxed;
use std::time::{Duration, SystemTime};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_dir(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "heather-editor-step2-{label}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 { 0x9e37_79b9_7f4a_7c15 } else { seed })
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn range(&mut self, upper: usize) -> usize {
        if upper == 0 { 0 } else { (self.next_u64() as usize) % upper }
    }
}

/// Apply one small realistic edit to `current` (sometimes restoring a slice from `original`)
/// and return `(edited_text, description)`.
fn mutate(rng: &mut Rng, original: &str, current: &str, step: usize) -> (String, String) {
    let ast = parse_file(current);
    let mut theorem_bodies: Vec<(usize, usize)> = Vec::new();
    let mut fn_spans: Vec<(usize, usize)> = Vec::new();
    let mut decl_spans: Vec<(usize, usize)> = Vec::new();

    for &root in &ast.roots {
        let span = ast[root].span;
        match &ast[root].kind.item {
            Item::Import(_) => {}
            Item::Theorem(_, _, body) => {
                decl_spans.push((span.start as usize, span.end as usize));
                let b = ast[*body].span;
                theorem_bodies.push((b.start as usize, b.end as usize));
            }
            Item::Fn(..) => {
                decl_spans.push((span.start as usize, span.end as usize));
                fn_spans.push((span.start as usize, span.end as usize));
            }
            _ => {
                decl_spans.push((span.start as usize, span.end as usize));
            }
        }
    }

    match rng.range(9) {
        // 0: Break a random theorem's proof body (proof-only edit!).
        0 if !theorem_bodies.is_empty() => {
            let (s, e) = theorem_bodies[rng.range(theorem_bodies.len())];
            let replacement = if rng.range(2) == 0 { "{ Refl() }" } else { "{ 0 }" };
            let mut out = String::with_capacity(current.len() + 16);
            out.push_str(&current[..s]);
            out.push_str(replacement);
            out.push_str(&current[e..]);
            (out, format!("break theorem body at {s}..{e} with {replacement}"))
        }
        // 1: Insert a comment / blank line at a random line boundary (tests span shifting).
        1 => {
            let lines: Vec<&str> = current.split_inclusive('\n').collect();
            let idx = rng.range(lines.len().max(1));
            let mut out = String::with_capacity(current.len() + 32);
            for (i, line) in lines.iter().enumerate() {
                if i == idx {
                    out.push_str(&format!("// fuzz comment {step}\n"));
                }
                out.push_str(line);
            }
            (out, format!("insert comment before line {idx}"))
        }
        // 2: Append a broken or valid theorem at the end of the file.
        2 => {
            let extra = match rng.range(3) {
                0 => format!("\ntheorem __fuzz_ok_{step}: 0 == 0 {{ Refl() }}\n"),
                1 => format!("\ntheorem __fuzz_bad_{step}: 0 == 1 {{ Refl() }}\n"),
                _ => format!("\nfn __fuzz_fn_{step}(x: Nat) -> Nat {{ x }}\n"),
            };
            (format!("{current}{extra}"), format!("append decl {step}"))
        }
        // 3: Corrupt a random `fn` body to introduce a broken function (cascade test).
        3 if !fn_spans.is_empty() => {
            let (s, e) = fn_spans[rng.range(fn_spans.len())];
            let slice = &current[s..e];
            if let Some(brace) = slice.find('{') {
                let mut out = String::with_capacity(current.len() + 32);
                out.push_str(&current[..s + brace]);
                out.push_str("{ __no_such_symbol_fuzz }");
                out.push_str(&current[e..]);
                return (out, format!("break fn body at {s}..{e}"));
            }
            (format!("{current}\n// noop {step}\n"), "noop".into())
        }
        // 4: Introduce a syntax error at a random declaration boundary.
        4 if !decl_spans.is_empty() => {
            let (s, _) = decl_spans[rng.range(decl_spans.len())];
            let mut out = String::with_capacity(current.len() + 40);
            out.push_str(&current[..s]);
            out.push_str("fn __syntax_err(x: Nat -> Nat { x }\n");
            out.push_str(&current[s..]);
            (out, format!("insert syntax error before byte {s}"))
        }
        // 5: Delete a random declaration near the end (keeps most of file intact).
        5 if decl_spans.len() > 2 => {
            let idx = decl_spans.len() - 1 - rng.range(decl_spans.len().min(5));
            let (s, e) = decl_spans[idx];
            let mut out = String::with_capacity(current.len());
            out.push_str(&current[..s]);
            out.push_str(&current[e..]);
            (out, format!("delete decl #{idx} ({s}..{e})"))
        }
        // 6: Revert back to original file (tests full recovery from broken states!).
        6 => (original.to_owned(), "revert to original".into()),
        // 7: Add spaces inside an existing declaration (tests raw_hash on broken decls).
        7 if !decl_spans.is_empty() => {
            let (s, e) = decl_spans[rng.range(decl_spans.len())];
            let slice = &current[s..e];
            if let Some(space) = slice.find(' ') {
                let mut out = String::with_capacity(current.len() + 4);
                out.push_str(&current[..s + space]);
                out.push_str("   ");
                out.push_str(&current[s + space..]);
                return (out, format!("insert spaces inside decl at {}", s + space));
            }
            (format!("{current}\n"), "trailing newline".into())
        }
        // 8: Append a broken fn + a caller of it (tests cascade suppression incrementally).
        _ => {
            let extra = format!(
                "\nfn __fuzz_broken_{step}() -> Nat {{ __missing_{step} }}\nfn __fuzz_caller_{step}() -> Nat {{ __fuzz_broken_{step}() }}\n"
            );
            (format!("{current}{extra}"), format!("append broken fn + caller {step}"))
        }
    }
}

#[test]
fn random_edits_on_lib_files_match_fresh_open() {
    let seed: u64 = std::env::var("HEATHER_EDITOR_FUZZ_SEED")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(0x2026_1223_5eed_0001);
    let mut rng = Rng::new(seed);
    let root = repo_root();
    let lib_dir = root.join("lib");
    let cache = temp_dir("fuzz-cache");
    let roots = Roots::new(&lib_dir, &Ok(lib_dir.clone())).unwrap();
    let overlays = BTreeMap::new();
    let skip = BTreeSet::new();
    let control = CheckControl::default();

    let files = [
        lib_dir.join("std/core/bool.hthr"),
        lib_dir.join("std/core/option.hthr"),
        lib_dir.join("std/core/result.hthr"),
        lib_dir.join("std/core/pair.hthr"),
        lib_dir.join("std/core/logic.hthr"),
        lib_dir.join("std/num/nat.hthr"),
    ];

    for path in &files {
        let original = fs::read_to_string(path).unwrap();
        let mut session = EditorSession::default();
        let initial_inc = session.check(&cache, path, &original, &roots, &overlays, &skip, &control, &mut |_| {});
        let initial_fresh = check_document(&cache, path, &original, &roots, &overlays, &skip, &mut |_| {});
        assert_eq!(
            initial_inc.diagnostics, initial_fresh.diagnostics,
            "seed={seed} initial check mismatch on {}",
            path.display()
        );

        let mut current = original.clone();
        for step in 0..24 {
            let (next, desc) = mutate(&mut rng, &original, &current, step);
            current = next;
            let inc = session.check(&cache, path, &current, &roots, &overlays, &skip, &control, &mut |_| {});
            let fresh = check_document(&cache, path, &current, &roots, &overlays, &skip, &mut |_| {});
            assert_eq!(
                inc.diagnostics,
                fresh.diagnostics,
                "seed={seed} file={} step={step} edit=({desc})\nincremental={:#?}\nfresh={:#?}",
                path.display(),
                inc.diagnostics,
                fresh.diagnostics
            );
        }
    }

    let _ = fs::remove_dir_all(&cache);
}

#[test]
fn proof_only_edit_in_large_file_short_circuits_and_matches_fresh() {
    let root = repo_root();
    let lib_dir = root.join("lib");
    let path = lib_dir.join("std/core/bool.hthr");
    let original = fs::read_to_string(&path).unwrap();
    let cache = temp_dir("proof-only");
    let roots = Roots::new(&lib_dir, &Ok(lib_dir.clone())).unwrap();
    let overlays = BTreeMap::new();
    let skip = BTreeSet::new();
    let control = CheckControl::default();

    let mut session = EditorSession::default();
    let mut cold_decls = 0usize;
    let first = session.check(&cache, &path, &original, &roots, &overlays, &skip, &control, &mut |_| {
        cold_decls += 1;
    });
    assert!(first.diagnostics.is_empty(), "{:?}", first.diagnostics);
    assert!(cold_decls > 20, "expected bool.hthr to have many decls, got {cold_decls}");

    // Find a theorem near the middle of bool.hthr and edit ONLY its proof body.
    let ast = parse_file(&original);
    let theorems: Vec<_> = ast
        .roots
        .iter()
        .filter_map(|&r| match &ast[r].kind.item {
            Item::Theorem(_, _, body) => Some(ast[*body].span),
            _ => None,
        })
        .collect();
    let mid = theorems[theorems.len() / 2];
    let mut edited = String::new();
    edited.push_str(&original[..mid.start as usize]);
    edited.push_str("{ Refl() }");
    edited.push_str(&original[mid.end as usize..]);

    let mut edit_decls = 0usize;
    let inc = session.check(&cache, &path, &edited, &roots, &overlays, &skip, &control, &mut |_| {
        edit_decls += 1;
    });
    let fresh = check_document(&cache, &path, &edited, &roots, &overlays, &skip, &mut |_| {});
    assert_eq!(inc.diagnostics, fresh.diagnostics);
    // Proof-only short-circuit checks ONLY the edited theorem (1 declaration!).
    assert_eq!(
        edit_decls, 1,
        "expected proof-only edit to elaborate 1 decl, elaborated {edit_decls} (out of {cold_decls})"
    );

    let _ = fs::remove_dir_all(&cache);
}

#[test]
fn a_stopped_check_is_no_answer_and_leaves_none() {
    let dir = temp_dir("cancel");
    let (cache, path) = (dir.join("cache"), dir.join("main.hthr"));
    let text = "\
fn countdown(m: Nat, acc: Nat) -> Nat {
    match m {
        Zero => acc,
        Succ(_, ih) => ih,
    }
}
fn burn(n: Nat) -> Nat {
    match n {
        Zero => 0,
        Succ(_, ih) => countdown(200, ih),
    }
}
theorem long: burn(200) == 0 { Refl() }
theorem wrong: 1 == 2 { Refl() }
theorem right: 1 == 1 { Refl() }
";
    let roots = Roots::new(&dir, &Ok(repo_root().join("lib"))).unwrap();
    let (overlays, skip) = (BTreeMap::new(), BTreeSet::new());
    let fresh = check_document(&cache, &path, text, &roots, &overlays, &skip, &mut |_| {});
    assert_eq!(fresh.diagnostics.len(), 1, "{:?}", fresh.diagnostics);
    // The text changes while each of the declarations is checked.
    for last in ["burn", "long", "wrong", "right"] {
        let mut session = EditorSession::default();
        let control = CheckControl::default();
        let mut begun = vec![];
        let result = session.check(&cache, &path, text, &roots, &overlays, &skip, &control, &mut |decl| {
            begun.push(decl.name.to_owned());
            if decl.name == last { control.superseded.store(true, Relaxed); }
        });
        assert!(result.cancelled, "{last}");
        assert_eq!(result.diagnostics, vec![], "{last}");
        assert_eq!(begun.last().unwrap(), last);
        // What it left behind goes into the next check, which finds the same.
        let next = session.check(&cache, &path, text, &roots, &overlays, &skip, &CheckControl::default(), &mut |_| {});
        assert!(!next.cancelled);
        assert_eq!(next.diagnostics, fresh.diagnostics, "{last}");
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn per_declaration_timeout_recovers_and_checks_following_declarations() {
    let dir = temp_dir("timeout");
    let cache = dir.join("cache");
    let path = dir.join("timeout.hthr");
    let src = "\
fn countdown(m: Nat, acc: Nat) -> Nat {
    match m {
        Zero => acc,
        Succ(_, ih) => ih,
    }
}
fn burn(n: Nat) -> Nat {
    match n {
        Zero => 0,
        Succ(_, ih) => countdown(4000, ih),
    }
}
theorem very_slow: burn(4000) == 0 { Refl() }
theorem after_slow: 1 == 2 { Refl() }
";
    fs::write(&path, src).unwrap();
    let roots = Roots::new(&dir, &Ok(repo_root().join("lib"))).unwrap();
    let overlays = BTreeMap::new();
    let skip = BTreeSet::new();
    let control = CheckControl {
        decl_timeout: Some(Duration::from_millis(200)),
        ..CheckControl::default()
    };

    let mut session = EditorSession::default();
    let result = session.check(&cache, &path, src, &roots, &overlays, &skip, &control, &mut |_| {});
    assert!(!result.cancelled);
    assert_eq!(result.diagnostics.len(), 2, "{:#?}", result.diagnostics);
    assert!(
        result.diagnostics[0].message.contains("time limit"),
        "{:?}",
        result.diagnostics[0]
    );
    assert!(
        result.diagnostics[1].message.contains("Refl()"),
        "{:?}",
        result.diagnostics[1]
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn what_a_proof_is_first_to_use_is_there_as_on_a_fresh_open() {
    let dir = temp_dir("first-use");
    let cache = dir.join("cache");
    let path = dir.join("main.hthr");
    let base = "\
import std::algebra::field;
import std::num::nat;
import std::data::list::list;
theorem used(a, b: Nat, h: a <= b): a <= b + 1 { by omega }
theorem same<K: AddCommMonoid>(x, y, z: K, h: x ≈ y): z + x ≈ z + x { K.refl(z + x) }
";
    // The checker looks for these in the text before it begins.
    let uses = [
        "theorem along<K: AddCommMonoid>({ x, y: K }, z: K, h: x ≈ y): z + x ≈ z + y { rw(h); K.refl(z + y) }",
        "fn pair(x: Nat) -> Pair<Nat, Nat> { (x, x) }",
        "theorem number<K: AddCommMonoid>(x: K): 0 + x ≈ x { K.zero_add(x) }",
        "theorem product(a, b: Nat): a * b + b == b + b * a { by ring }",
        "theorem turned(a, b: Nat, h: a == b): b == a { by grind }",
        "fn two(x: Nat) -> List<Nat> { [x, x] }",
        "fn part<K: OrderedField>(x, y: K, h: 0 < y) -> K { x / y }",
        "theorem above<K: OrderedField>(x: K, h: 0 < x): 0 < x⁻¹ { by positivity }",
    ];
    let roots = Roots::new(&dir, &Ok(repo_root().join("lib"))).unwrap();
    let (overlays, skip, control) = (BTreeMap::new(), BTreeSet::new(), CheckControl::default());
    for used in uses {
        let mut session = EditorSession::default();
        let first = session.check(&cache, &path, base, &roots, &overlays, &skip, &control, &mut |_| {});
        assert_eq!(first.diagnostics, vec![]);
        let text = format!("{base}{used}\n");
        let edited = session.check(&cache, &path, &text, &roots, &overlays, &skip, &control, &mut |_| {});
        let fresh = check_document(&cache, &path, &text, &roots, &overlays, &skip, &mut |_| {});
        assert_eq!(edited.diagnostics, fresh.diagnostics, "{used}");
        assert_eq!(fresh.diagnostics, vec![], "{used}");
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_file_behind_an_import_is_read_again_when_its_time_changes() {
    let dir = temp_dir("stamps");
    let (cache, path, base) = (dir.join("cache"), dir.join("main.hthr"), dir.join("base.hthr"));
    let hour = Duration::from_secs(3600);
    let write = |value: u8, time: SystemTime| {
        fs::write(&base, format!("fn value -> Nat {{ {value} }}\n")).unwrap();
        fs::File::options().write(true).open(&base).unwrap().set_modified(time).unwrap();
    };
    let roots = Roots::new(&dir, &Ok(repo_root().join("lib"))).unwrap();
    let (overlays, skip, control) = (BTreeMap::new(), BTreeSet::new(), CheckControl::default());
    let mut session = EditorSession::default();
    // The text changes each time, as when somebody types.
    let mut errors = |i: u32| {
        let text = format!("import base;\ntheorem one: value == 1 {{ Refl() }}\nfn f{i} -> Nat {{ {i} }}\n");
        session.check(&cache, &path, &text, &roots, &overlays, &skip, &control, &mut |_| {}).diagnostics.len()
    };
    let old = SystemTime::now() - hour;
    write(1, old);
    assert_eq!(errors(0), 0);
    // Nothing says that this is another text, so nothing reads it.
    write(2, old);
    assert_eq!(errors(1), 0);
    write(2, old + Duration::from_secs(1));
    assert_eq!(errors(2), 1);
    // A file that was just written may change again within the same tick.
    let now = SystemTime::now();
    write(1, now);
    assert_eq!(errors(3), 0);
    write(2, now);
    assert_eq!(errors(4), 1);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn closing_an_unsaved_import_restores_the_text_on_disk() {
    let dir = temp_dir("close-import").canonicalize().unwrap();
    let (cache, path, base) = (dir.join("cache"), dir.join("main.hthr"), dir.join("base.hthr"));
    // Use a file old enough for the editor to rely on its timestamp.
    fs::write(&base, "fn value -> Nat { 1 }\n").unwrap();
    let old = SystemTime::now() - Duration::from_secs(3600);
    fs::File::options().write(true).open(&base).unwrap().set_modified(old).unwrap();
    let text = "import base;\ntheorem one: value == 1 { Refl() }\n";
    let roots = Roots::new(&dir, &Ok(repo_root().join("lib"))).unwrap();
    let (skip, control) = (BTreeSet::new(), CheckControl::default());
    let mut session = EditorSession::default();
    let mut errors = |open: &BTreeMap<PathBuf, String>| {
        session.check(&cache, &path, text, &roots, open, &skip, &control, &mut |_| {}).diagnostics.len()
    };
    let mut open = BTreeMap::new();
    assert_eq!(errors(&open), 0);
    open.insert(base.clone(), "fn value -> Nat { 2 }\n".to_owned());
    assert_eq!(errors(&open), 1);
    open.remove(&base);
    assert_eq!(errors(&open), 0);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn goals_follow_an_edit_above_them() {
    use heather_elab_v2_arena::{Stop, goal_at};
    let dir = temp_dir("goals");
    let (cache, path) = (dir.join("cache"), dir.join("main.hthr"));
    let roots = Roots::new(&dir, &Ok(repo_root().join("lib"))).unwrap();
    let (overlays, skip, control) = (BTreeMap::new(), BTreeSet::new(), CheckControl::default());
    let mut session = EditorSession::default();
    let text = |value: &str| format!("fn value() -> {value}\ntheorem same: 1 == 1 {{\n    let y = value();\n    Refl()\n}}\n");
    let mut kind_of_y = |text: &str, check: bool| {
        if check { assert_eq!(session.check(&cache, &path, text, &roots, &overlays, &skip, &control, &mut |_| {}).diagnostics, vec![]); }
        let at = text.find("Refl").unwrap() as u32;
        let stopped = Stop::default();
        stopped.flag.store(true, Relaxed);
        assert!(session.info_at(text, at, &stopped).is_empty());
        let items = session.info_at(text, at, &Stop::default());
        // Even when the declaration is cached, an old request gets no answer.
        assert!(session.info_at(text, at, &stopped).is_empty());
        let goal = goal_at(&items, at).unwrap();
        goal.context.iter().find(|(name, _)| name == "y").unwrap().1.clone()
    };
    assert_eq!(kind_of_y(&text("Nat { 1 }"), true), "Nat");
    // `same` is the same text in the same place each time.
    assert_eq!(kind_of_y(&text("Type { Nat }"), true), "Type");
    // Asked before the new text is checked.
    assert_eq!(kind_of_y(&text("Nat { 1 }"), false), "Nat");
    let _ = fs::remove_dir_all(&dir);
}

/// Another version of the checker deletes the folder in the cache only if it
/// gets the exclusive lock (`src/folder.rs`).
#[cfg(unix)]
#[test]
fn an_open_file_keeps_its_folder_in_the_cache() {
    let dir = temp_dir("lock");
    let (cache, path) = (dir.join("cache"), dir.join("main.hthr"));
    fs::write(dir.join("other.hthr"), "fn one -> Nat { 1 }\n").unwrap();
    let roots = Roots::new(&dir, &Ok(repo_root().join("lib"))).unwrap();
    let mut session = EditorSession::default();
    let mut check = |text: &str| {
        let found = session.check(&cache, &path, text, &roots, &BTreeMap::new(), &BTreeSet::new(), &CheckControl::default(), &mut |_| {});
        assert!(found.diagnostics.is_empty(), "{:?}", found.diagnostics);
    };
    let lock = || fs::File::options().write(true).open(heather_k1_modules::folder(&cache).join("lock")).unwrap();
    check("import other;\ntheorem right: one == 1 { Refl() }\n");
    assert!(lock().try_lock().is_err());
    // It goes on from the last check here, without opening the cache again.
    check("import other;\ntheorem right: 1 == one { Refl() }\n");
    assert!(lock().try_lock().is_err());
    drop(session);
    lock().try_lock().unwrap();
    fs::remove_dir_all(dir).unwrap();
}

/// The reader of machine code finds its errors in functions above. They stay in
/// their place when the text changes there, or in front.
#[test]
fn an_error_can_be_in_another_declaration() { heather_k1::nesting::deep(errors_elsewhere) }

fn errors_elsewhere() {
    let dir = temp_dir("elsewhere");
    let (cache, path) = (dir.join("cache"), dir.join("main.hthr"));
    let text = "\
import native::native;
import native::forms;

fn first(x: BitVec(64)) → BitVec(64) { x }

fn counts(n: Nat) → Nat { n }

fn code → Native(counts) { by read }

theorem last: 1 == 1 { Refl() }
";
    let roots = Roots::new(&dir, &Ok(repo_root().join("lib"))).unwrap();
    let (overlays, skip) = (BTreeMap::new(), BTreeSet::new());
    let mut session = EditorSession::default();
    let edits = [("", ""), ("theorem last", "// Nothing.\ntheorem last"), ("counts(n: Nat) → Nat {", "counts(n:   Nat)   → Nat {"), ("fn first", "\n\nfn first"), ("BitVec(64) { x }", "BitVec(64) { x + 0 }")];
    for (from, to) in edits {
        let text = text.replacen(from, to, 1);
        let found = session.check(&cache, &path, &text, &roots, &overlays, &skip, &CheckControl::default(), &mut |_| {}).diagnostics;
        let [error] = &found[..] else { panic!("{found:?}") };
        assert!(error.message.contains("`read` can't make code for `Nat`"), "{}", error.message);
        assert!(text[error.span.start as usize..].starts_with("Nat {"), "{to:?}: {:?}", &text[error.span.start as usize..]);
        assert_eq!(found, check_document(&cache, &path, &text, &roots, &overlays, &skip, &mut |_| {}).diagnostics);
    }
    let _ = fs::remove_dir_all(&dir);
}

/// The same if the spaces there changed before the error was there.
#[test]
fn an_error_can_come_after_an_edit_elsewhere() { heather_k1::nesting::deep(|| {
    let dir = temp_dir("later");
    let (cache, path) = (repo_root().join("target/k1-cache"), dir.join("main.hthr"));
    let roots = Roots::new(&dir, &Ok(repo_root().join("lib"))).unwrap();
    let (overlays, skip, control) = (BTreeMap::new(), BTreeSet::new(), CheckControl::default());
    let mut session = EditorSession::default();
    let (fine, wrong) = ("fn code → Nat { 1 }", "fn code → Native(counts) { by read }");
    for (space, code) in [("", fine), ("  ", fine), ("  ", wrong), ("", wrong)] {
        let text = format!("import native::native;\nimport native::forms;\nfn counts(n: Nat) → {space}Nat {{ n }}\n{code}\n");
        let found = session.check(&cache, &path, &text, &roots, &overlays, &skip, &control, &mut |_| {}).diagnostics;
        assert_eq!(found.len(), (code == wrong) as usize, "{found:?}");
        for d in found { assert!(text[d.span.start as usize..].starts_with("Nat {"), "{:?}", &text[d.span.start as usize..]); }
    }
    let _ = fs::remove_dir_all(&dir);
}) }
