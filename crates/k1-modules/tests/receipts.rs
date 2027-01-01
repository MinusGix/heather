//! A receipt is only a shortcut. After any edit, a check that uses receipts
//! accepts and refuses the same files, for the same reason, and elaborates
//! the same modules as one that opens everything. So does one that has no
//! cache at all.
use heather_k1::Decl;
use heather_k1_modules::{Build, Segment, build_files, check_files, files};
use std::{collections::BTreeSet, fs, path::{Path, PathBuf}};

struct Project(PathBuf);

impl Project {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("heather-receipts-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir.canonicalize().unwrap())
    }

    fn write(&self, name: &str, text: &str) { fs::write(self.0.join(format!("{name}.hthr")), text).unwrap() }

    fn run(&self, check: fn(&Path, &[files::Source]) -> std::io::Result<Build>, cache: &str, entry: &str) -> Result<Build, String> {
        let files = files::discover_all(&[&self.0.join(format!("{entry}.hthr"))], &self.0)?;
        check(&self.0.join(cache), &files).map_err(|e| e.to_string())
    }

    fn check(&self, entry: &str) -> Build { self.run(|dir, files| check_files(dir, files), "cache", entry).unwrap() }
}

impl Drop for Project {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn names<'a>(names: impl IntoIterator<Item = &'a String>) -> Vec<&'a str> { names.into_iter().map(String::as_str).collect() }

/// A partial check advances only some receipts. A later check must account
/// for changes since *each importer* was checked, even in a different run.
fn check_since_last_import(name: &str, middle: bool, edit_again: bool) {
    let p = Project::new(name);
    p.write("base", "fn f(x: Nat) → Nat { x }\n");
    p.write("middle", "import base;\nfn g(x: Nat) → Nat { f(x) }\n");
    let import = if middle { "middle" } else { "base" };
    p.write("top", &format!("import {import};\ntheorem t(x: Nat): f(x) == x {{ Refl() }}\n"));
    p.check("top");
    p.write("base", "fn f(x: Nat) → Nat { Succ(x) }\n");
    p.check("base");
    if edit_again {
        // The most recent edit is harmless. The one before it matters.
        p.write("base", "fn f(x: Nat) → Nat { Succ(x) }\nfn fresh → Nat { 2 }\n");
    }
    let cold = p.run(|dir, files| check_files(dir, files), "empty", "top").unwrap_err();
    assert!(cold.contains("top.hthr:2:") && cold.contains("Refl()"), "{cold}");
    for _ in 0..2 {
        let warm = p.run(|dir, files| check_files(dir, files), "cache", "top").unwrap_err();
        assert_eq!(warm, cold);
    }
    p.write("base", "fn f(x: Nat) → Nat { x }\n");
    p.check("top");
    assert!(p.check("top").modules.is_empty());
}

#[test]
fn a_delta_is_relative_to_the_importers_last_check() {
    check_since_last_import("local-delta", false, true)
}

#[test]
fn a_reopened_module_propagates_changes_from_a_partial_check() {
    check_since_last_import("transitive-delta", true, false)
}

#[test]
fn only_what_changed_is_opened() {
    let p = Project::new("opened");
    p.write("base", "fn f(x: Nat) → Nat { Succ(x) }\ntheorem t(x: Nat): f(x) == Succ(x) { Refl() }\n");
    p.write("side", "fn s(x: Nat) → Nat { x }\n");
    p.write("mid", "import base;\nfn g(x: Nat) → Nat { f(f(x)) }\n");
    p.write("top", "import mid;\nimport side;\ntheorem u(x: Nat): g(x) == Succ(Succ(x)) { Refl() }\n");
    let first = p.check("top");
    assert_eq!(names(&first.checked), ["base", "mid", "side", "top"]);
    assert_eq!(first.declared["base"].count, 2);

    let again = p.check("top");
    assert!(again.modules.is_empty() && again.checked.is_empty());
    assert_eq!(again.declared["base"].count, 2);

    // Neither a comment nor a proof changes what the others see.
    p.write("base", "// New.\nfn f(x: Nat) → Nat { Succ(x) }\ntheorem t(x: Nat): f(x) == Succ(x) { Refl() }\n");
    let comment = p.check("top");
    assert_eq!((names(comment.modules.keys()), comment.checked.len()), (vec!["base"], 0));
    p.write("base", "fn f(x: Nat) → Nat { Succ(x) }\ntheorem t(x: Nat): f(x) == Succ(x) { let y = x; Refl() }\n");
    let proof = p.check("top");
    assert_eq!((names(proof.modules.keys()), names(&proof.checked)), (vec!["base"], vec!["base"]));

    // The end of the project needs all of its imports, but not to check them.
    p.write("top", "import mid;\nimport side;\ntheorem u(x: Nat): s(g(x)) == Succ(Succ(x)) { Refl() }\n");
    let leaf = p.check("top");
    assert_eq!((leaf.modules.len(), names(&leaf.checked)), (4, vec!["top"]));

    // A damaged receipt is as good as none.
    for file in fs::read_dir(heather_k1_modules::folder(&p.0.join("cache")).join("receipts")).unwrap() {
        let path = file.unwrap().path();
        let mut bytes = fs::read(&path).unwrap();
        if bytes.len() > 40 {
            bytes[40] ^= 1;
            fs::write(path, bytes).unwrap();
        }
    }
    let damaged = p.check("top");
    assert_eq!((damaged.modules.len(), damaged.checked.len()), (4, 0));
}

/// `three` mentions no number, and neither does the text of `user`. What it
/// proves rests on one all the same.
#[test]
fn an_instance_can_rest_on_one_of_another_class() {
    let p = Project::new("instances");
    let base = |n: usize| format!("class Mark<A> {{ mark: A }}\nclass Point<A> {{ point: A }}\nfn point<A: Point>(x: A) → A {{ A.point }}
        inst fn first → Mark<Nat> {{ Mark {{ mark: {n} }} }}\ninst fn three → Point<Nat> {{ Point {{ point: first.mark }} }}\n");
    p.write("user", "import base;\ntheorem t: three.point = 3 { Refl() }\nfn found → Nat { point(0) }\ntheorem u: found = 3 { Refl() }\n");
    p.write("top", "import user;\nfn unused → Nat { 0 }\n");
    p.write("base", &base(3));
    assert_eq!(p.check("top").checked.len(), 3);
    p.write("base", &base(4));
    // With an old `t`, this would check.
    p.write("top", "import base;\nimport user;\ntheorem wrong: 4 = 3 { t }\ntheorem worse: Empty { have h: 4 = 3 := wrong; by omega }\n");
    let error = p.run(|dir, files| check_files(dir, files), "cache", "top").unwrap_err();
    assert!(error.contains("user.hthr:2:30: error: `Refl()` proves an equality only when both sides compute to the same value"), "{error}");
    p.write("base", &base(3));
    assert!(p.check("user").checked.is_empty());
}

/// Texts for each module. Some change what others see and some don't, and
/// some are wrong by themselves or together with others.
const VERSIONS: &[(&str, &[&str])] = &[
    ("base", &[
        "fn f(x: Nat) → Nat { Succ(x) }\nfn k → Nat { 1 }\n",
        "// Only a comment.\nfn f(x: Nat) → Nat { Succ(x) }\nfn k → Nat { 1 }\n",
        "fn f(x: Nat) → Nat { x }\nfn k → Nat { 1 }\n",
        "fn f(y: Nat) → Nat { Succ(y) }\npriv fn k → Nat { 1 }\n",
        "axiom f(x: Nat): Nat;\nfn k → Nat { 1 }\n",
        "fn f(x: Nat) → Nat { Succ(x) }\nfn k → Nat { 1 }\nfn s(x: Nat) → Nat { x }\n",
        "fn f(x: Nat → Nat { x }\n",
        "fn f(x: Nat) → Nat { missing }\n",
    ]),
    ("class", &[
        "class Point<A> { point: A }\nfn point<A: Point>(x: A) → A { A.point }\ninstance Point<Nat> { point := 0 }\n",
        "class Point<A> { point: A }\nfn point<A: Point>(x: A) → A { A.point }\ninstance Point<Nat> { point := 1 }\n",
        "class Point<A> { point: A }\nfn point<A: Point>(x: A) → A { A.point }\n",
        "class Point<A> { point: A }\nfn point<A: Point>(x: A) → A { A.point }\ninstance Point<Nat> { point := 0 }\ninstance Point<Unit> { point := tt }\n",
        "class Point<A> { point: A }\nfn point<A: Point>(x: A) → A { A.point }\nclass Mark<A> { mark: A }\nfn mark<A: Mark>(x: A) → A { A.mark }\ninstance Mark<Nat> { mark := 0 }\ninstance Point<Nat> { point := mark(0) }\n",
        "class Point<A> { point: A }\nfn point<A: Point>(x: A) → A { A.point }\nclass Mark<A> { mark: A }\nfn mark<A: Mark>(x: A) → A { A.mark }\ninstance Mark<Nat> { mark := 1 }\ninstance Point<Nat> { point := mark(0) }\n",
    ]),
    ("mid", &[
        "import base;\nfn g(x: Nat) → Nat { f(f(x)) }\ntheorem p(x: Nat): x == x { Refl() }\n",
        "import base;\nfn g(x: Nat) → Nat { f(f(x)) }\ntheorem p(x: Nat): x == x { let y = x; Refl() }\n",
        "export import base;\nfn g(x: Nat) → Nat { Succ(f(x)) }\ntheorem p(x: Nat): x == x { Refl() }\n",
        "import base::{f};\nfn g(x: Nat) → Nat { f(f(x)) }\ntheorem p(x: Nat): x == x { Refl() }\n",
        "import base;\npriv fn h → Nat { k }\nfn g(x: Nat) → Nat { f(f(x)) }\ntheorem p(x: Nat): x == x { Refl() }\n",
    ]),
    ("side", &[
        "fn s(x: Nat) → Nat { x }\n",
        "axiom s(x: Nat): Nat;\n",
        "import class;\nfn s(x: Nat) → Nat { point(0) }\n",
    ]),
    ("top", &[
        "import mid;\nimport side;\ntheorem u(x: Nat): g(x) == g(x) { Refl() }\nfn v → Nat { s(g(0)) }\n",
        "import mid;\nimport side;\ntheorem u(x: Nat): g(x) == Succ(Succ(x)) { Refl() }\n",
        "import mid;\nimport side;\nimport class;\nfn v → Nat { point(0) }\ntheorem w: v == 0 { Refl() }\n",
        "import base;\nimport mid;\nfn v → Nat { f(k) }\ntheorem w(x: Nat): x == x { p(x) }\n",
    ]),
];

#[test]
fn receipts_and_segments_change_no_answer() {
    let p = Project::new("answers");
    for (name, texts) in VERSIONS { p.write(name, texts[0]) }
    let mut seed = 1u64;
    let mut random = |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % n as u64) as usize
    };
    let (mut accepted, mut refused, mut skipped) = (0, BTreeSet::new(), 0);
    for _ in 0..400 {
        let (name, texts) = VERSIONS[random(VERSIONS.len())];
        // Mostly go back to the first text, so that most projects are correct.
        let text = if random(3) > 0 { 0 } else { random(texts.len()) };
        p.write(name, texts[text]);
        let _ = fs::remove_dir_all(p.0.join("empty"));
        let none = p.run(|dir, files| build_files(dir, files), "empty", "top").err();
        match (p.run(|dir, files| check_files(dir, files), "cache", "top"), p.run(|dir, files| build_files(dir, files), "other", "top")) {
            (Ok(short), Ok(full)) => {
                assert_eq!(none, None);
                assert_eq!(short.checked, full.checked);
                assert_eq!(format!("{:?}", short.declared), format!("{:?}", full.declared));
                accepted += 1;
                skipped += full.modules.len() - short.modules.len();
            }
            (Err(short), Err(full)) => {
                assert_eq!(none.as_ref(), Some(&full));
                assert_eq!(short, full);
                refused.insert(full);
            }
            (short, full) => panic!("{:?} with receipts, {:?} without, {none:?} without a cache", short.err(), full.err()),
        }
    }
    assert!(accepted > 100 && refused.len() > 8 && skipped > 300, "{accepted} accepted, {skipped} skipped, refused: {refused:#?}");
}

/// A module is left alone while it would see the same. So names come and go here
/// that nobody asked for, that mean two things, that hide another one, or that only
/// a member, a part of a name or an operator leads to.
const NAMES: &[(&str, &[&str])] = &[
    ("low", &[
        "fn f(x: Nat) → Nat { Succ(x) }\ntheorem f_is(x: Nat): f(x) == Succ(x) { Refl() }\n",
        "fn unused → Nat { 7 }\nfn f(x: Nat) → Nat { Succ(x) }\ntheorem f_is(x: Nat): f(x) == Succ(x) { Refl() }\ntheorem more(x: Nat): x == x { Refl() }\n",
        "fn f(x: Nat) → Nat { Succ(x) }\nfn g → Nat { 7 }\ntheorem f_is(x: Nat): f(x) == Succ(x) { Refl() }\n",
        "fn f(x: Nat) → Nat { Succ(x) }\ntheorem f_is(y: Nat): f(y) == Succ(y) { Refl() }\n",
        "fn h(x: Nat) → Nat { Succ(x) }\nfn f(x: Nat) → Nat { h(x) }\ntheorem f_is(x: Nat): f(x) == Succ(x) { Refl() }\n",
        "theorem f_is(x: Nat): Succ(x) == Succ(x) { Refl() }\nfn f(x: Nat) → Nat { Succ(x) }\n",
        "fn f(x: Nat) → Nat { Succ(x) }\npriv fn local → Nat { 3 }\ntheorem f_is(x: Nat): f(x) == Succ(x) { Refl() }\n",
        "fn f(x: Nat) → Nat { Succ(x) }\nfn Shape::size(s: Nat) → Nat { s }\ntheorem f_is(x: Nat): f(x) == Succ(x) { Refl() }\n",
    ]),
    ("shape", &[
        "inductive Shape { dot, line(n: Nat) }\nfn Shape::len(s: Shape) → Nat { match s { dot => 0, line(n) => n } }\nclass Zero_<A> { zero_: A }\ninstance Zero_<Nat> { zero_ := 0 }\n",
        "inductive Shape { dot, line(n: Nat) }\nfn Shape::len(s: Shape) → Nat { match s { dot => 0, line(n) => n } }\nfn Shape::twice(s: Shape) → Nat { 2 }\nclass Zero_<A> { zero_: A }\ninstance Zero_<Nat> { zero_ := 0 }\n",
        "inductive Shape { dot, line(n: Nat), box }\nfn Shape::len(s: Shape) → Nat { match s { dot => 0, line(n) => n, box => 4 } }\nclass Zero_<A> { zero_: A }\ninstance Zero_<Nat> { zero_ := 0 }\n",
        "inductive Shape { dot, line(n: Nat) }\nfn Shape::len(s: Shape) → Nat { match s { dot => 0, line(n) => n } }\nclass Zero_<A> { zero_: A }\nclass Also<A> { zero_: A }\ninstance Zero_<Nat> { zero_ := 0 }\n",
        "inductive Shape { dot, line(n: Nat) }\nfn Shape::len(s: Shape) → Nat { match s { dot => 0, line(n) => n } }\nclass Zero_<A> { zero_: A }\nclass Also<A> { zero_: A }\ninstance Also<Nat> { zero_ := 0 }\ninstance Zero_<Nat> { zero_ := 0 }\n",
        "inductive Shape { dot, line(n: Nat) }\nfn Shape::len(s: Shape) → Nat { match s { dot => 0, line(n) => n } }\nclass Zero_<A> { zero_: A }\ninstance Zero_<Nat> { zero_ := 0 }\ninstance Zero_<Shape> { zero_ := dot }\n",
    ]),
    ("other", &[
        "fn o → Nat { 5 }\n",
        "fn o → Nat { 5 }\nfn f(x: Nat) → Nat { x }\n",
        "fn o → Nat { 5 }\nfn g → Nat { 5 }\n",
        "fn o → Nat { 5 }\nfn dot → Nat { 5 }\n",
        "fn o → Nat { 5 }\npriv fn f(x: Nat) → Nat { x }\n",
        "import low;\nfn o → Nat { f(4) }\n",
        "export import low;\nfn o → Nat { f(4) }\n",
        "fn o → Nat { 5 }\nnamespace Inner { fn f(x: Nat) → Nat { x } }\n",
    ]),
    ("mid", &[
        "import low;\nimport shape;\nfn g(x: Nat) → Nat { f(f(x)) }\nfn long(s: Shape) → Nat { s.len() }\nfn made → Nat { len(line(3)) }\nnamespace Shape { fn again(s: Shape) → Nat { len(s) } }\n",
        "import low;\nimport shape;\nfn g(x: Nat) → Nat { f(f(x)) }\nfn long(s: Shape) → Nat { s.len() }\nnamespace Inner { fn deep → Nat { f(0) } }\n",
        "import low;\nimport shape;\nfn g(x: Nat) → Nat { f(f(x)) }\nfn long(s: Shape) → Nat { s.len() }\nfn zero → Nat { Nat.zero_ }\n",
        "import low;\nimport shape;\nfn f(x: Nat) → Nat { x }\nfn g(x: Nat) → Nat { f(f(x)) }\nfn long(s: Shape) → Nat { s.len() }\n",
        "export import low;\nimport shape;\nfn g(x: Nat) → Nat { f(f(x)) }\nfn long(s: Shape) → Nat { s.len() }\n",
    ]),
    ("top", &[
        "import mid;\nimport other;\nimport low;\ntheorem t(x: Nat): g(f(x)) == g(Succ(x)) { Refl() }\nfn five → Nat { o }\n",
        "import other;\nimport mid;\nimport shape;\nfn all(s: Shape) → Nat { match s { dot => long(dot), line(n) => g(n) } }\n",
        "import low;\nimport other;\nfn Shape::size(s: Nat) → Nat { s }\ntheorem t(x: Nat): f(x) == Succ(x) { f_is(x) }\n",
        "import mid;\nimport other;\nfn g → Nat { 1 }\nfn h → Nat { g }\n",
        "import low;\nimport mid;\nimport other;\nnamespace Inner { fn deep → Nat { f(o) } }\n",
    ]),
];

#[test]
fn a_module_that_sees_the_same_is_the_same() {
    let p = Project::new("names");
    let content = |b: &Build| b.modules.iter().map(|(name, m)| format!("{name}: {:?} {:?}", m.interface(), m.declarations().iter().map(|s| (&s.name, s.content)).collect::<Vec<_>>())).collect::<Vec<_>>();
    // A new check can load a new name that it guessed from the text and then didn't use.
    // So the numbers in a kept proof can be others, and stand for the same.
    let same_bodies = |cold: &Build, warm: &Build| for (name, new) in &cold.modules {
        let old = &warm.modules[name];
        for row in new.declarations() {
            let of = |m: &Segment| match m.body(m.id(name, &row.name).unwrap()).unwrap() {
                Some(Decl::Def { ty, body, .. }) => Some([ty, body].map(|x| new.relocate(m, x).unwrap())),
                _ => None,
            };
            assert_eq!(of(new), of(old), "{name}: {}", row.name);
        }
    };
    for (name, texts) in NAMES { p.write(name, texts[0]) }
    let mut seed = 5u64;
    let mut random = |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % n as u64) as usize
    };
    let (mut accepted, mut refused, mut kept) = (0, BTreeSet::new(), 0);
    for _ in 0..600 {
        let (name, texts) = NAMES[random(NAMES.len())];
        let text = if random(2) > 0 { 0 } else { random(texts.len()) };
        let edited = name != "top" && fs::read_to_string(p.0.join(format!("{name}.hthr"))).unwrap() != texts[text];
        p.write(name, texts[text]);
        let _ = fs::remove_dir_all(p.0.join("empty"));
        match (p.run(|dir, files| build_files(dir, files), "empty", "top"), p.run(|dir, files| build_files(dir, files), "other", "top")) {
            (Ok(cold), Ok(warm)) => {
                assert_eq!(content(&cold), content(&warm));
                same_bodies(&cold, &warm);
                accepted += 1;
                if edited && warm.checked.iter().all(|checked| checked == name) { kept += 1 }
            }
            (Err(cold), Err(warm)) => {
                assert_eq!(cold, warm);
                refused.insert(cold);
            }
            (cold, warm) => panic!("{:?} without a cache, {:?} with one", cold.err(), warm.err()),
        }
    }
    assert!(accepted > 150 && refused.len() > 8 && kept > 30, "{accepted} accepted, {kept} kept, refused: {refused:#?}");
}

/// A new name reaches those who asked for it when it meant nothing, and nobody else.
#[test]
fn a_new_name_reaches_who_asked_for_it() {
    let base = "class Zero_<A> { zero_: A }\ninstance Zero_<Nat> { zero_ := 0 }\nfn f(x: Nat) → Nat { Succ(x) }\n";
    for (case, extra, user, reached) in [
        ("nobody", "fn new → Nat { 7 }", "fn u → Nat { f(1) }", false),
        ("own", "fn u → Nat { 7 }", "fn u → Nat { f(1) }", false),
        ("inner", "fn Inner::f(x: Nat) → Nat { x }", "namespace Inner { fn u → Nat { f(1) } }", true),
        ("elsewhere", "fn Inner::f(x: Nat) → Nat { x }", "namespace Outer { fn u → Nat { f(1) } }", false),
        ("member", "class Also<A> { zero_: A }\ninstance Also<Nat> { zero_ := 1 }", "fn u → Nat { Nat.zero_ }", true),
        ("another member", "class Also<A> { one_: A }\ninstance Also<Nat> { one_ := 1 }", "fn u → Nat { Nat.zero_ }", false),
    ] {
        let p = Project::new(&format!("reached-{}", case.replace(' ', "-")));
        p.write("user", &format!("import base;\n{user}\n"));
        p.write("base", base);
        p.check("user");
        p.write("base", &format!("{base}{extra}\n"));
        let run = |cache| p.run(|dir, files| build_files(dir, files), cache, "user");
        match (run("cache"), run("empty")) {
            (Ok(warm), Ok(cold)) => {
                assert_eq!(warm.checked.contains("user"), reached, "{case}");
                let found = |b: &Build| b.modules["user"].declarations().iter().map(|s| s.content).collect::<Vec<_>>();
                assert_eq!(found(&warm), found(&cold), "{case}");
            }
            (Err(warm), Err(cold)) => {
                assert!(reached, "{case}: {cold}");
                assert_eq!(warm, cold, "{case}");
            }
            (warm, cold) => panic!("{case}: {:?} with a cache, {:?} without", warm.err(), cold.err()),
        }
    }
}

/// Of two instances that are the same, the older one is taken. How old they are
/// depends on what their modules import, which `top` doesn't say. So an import
/// anywhere above can change what `top` is made of, and the cache has to see it.
#[test]
fn the_cache_knows_which_instance_is_older() {
    let p = Project::new("older");
    let other = "import class;\ninstance Point<Nat> { point := Succ(0) }\n";
    let versions: &[(&str, &[&str])] = &[
        ("empty", &["fn nothing → Nat { 0 }\n"]),
        ("class", &["class Point<A> { point: A }\nfn point<A: Point>(x: A) → A { A.point }\n"]),
        ("one", &["import class;\ninst fn a → Point<Nat> { Point { point: 1 } }\n", "import class;\nimport empty;\ninst fn a → Point<Nat> { Point { point: 1 } }\n",
            "import class;\ninst fn a → Point<Nat> { Point { point: 2 } }\n", "import class;\npriv inst fn a → Point<Nat> { Point { point: 1 } }\n"]),
        ("two", &["import class;\ninst fn b → Point<Nat> { Point { point: 1 } }\n", "import class;\nimport empty;\ninst fn b → Point<Nat> { Point { point: 1 } }\n", "import class;\n", other]),
        ("mid", &["import one;\nimport two;\n", "import two;\nimport one;\n", "import one;\n", "import two;\n", "export import one;\nexport import two;\n"]),
        ("top", &["import class;\nimport mid;\nfn found → Nat { point(0) }\n", "import mid;\nimport class;\nfn found → Nat { point(0) }\n",
            "import class;\nimport mid;\ninst fn own → Point<Nat> { Point { point: 1 } }\nfn found → Nat { point(0) }\n"]),
    ];
    let content = |b: &Build| b.modules.iter().map(|(name, m)| format!("{name}: {:?}", m.declarations().iter().map(|s| (&s.name, s.content)).collect::<Vec<_>>())).collect::<Vec<_>>();
    let check = |cache| p.run(|dir, files| build_files(dir, files), cache, "top").map(|b| content(&b));
    let top = |all: &Vec<String>| all.iter().find(|m| m.starts_with("top")).unwrap().clone();
    for (name, texts) in versions { p.write(name, texts[0]) }
    let from_one = top(&check("cache").unwrap());
    p.write("one", versions[2].1[1]);
    let from_two = top(&check("cache").unwrap());
    assert_ne!(from_one, from_two);
    p.write("two", versions[3].1[1]);
    assert_eq!(from_one, top(&check("cache").unwrap()));

    let mut seen = [BTreeSet::new(), BTreeSet::new()];
    let mut at = 7usize;
    for _ in 0..150 {
        at = at * 1_103_515_245 % 2_147_483_647;
        let (name, texts) = versions[2 + at / 64 % 4];
        p.write(name, texts[at / 1024 % texts.len()]);
        let _ = fs::remove_dir_all(p.0.join("none"));
        let [none, some] = ["none", "cache"].map(check);
        assert_eq!(none, some);
        match some { Ok(content) => seen[0].insert(top(&content)), Err(e) => seen[1].insert(e.lines().next().unwrap().to_owned()) };
    }
    let [found, refused] = seen;
    assert!(found.len() > 3 && found.contains(&from_one) && found.contains(&from_two), "{found:#?}");
    assert!(refused.iter().any(|e| e.contains("two instances of `Point<Nat>` fit here, `b` from `two` and `a` from `one`, and")), "{refused:#?}");
}

/// Whoever has `T` has both instances here, so they are no conflict. If `kind`
/// stops importing one of them, they are, and nothing else says so.
#[test]
fn the_cache_knows_what_comes_with_a_type() {
    let p = Project::new("comes-with");
    p.write("empty", "fn nothing → Nat { 0 }\n");
    p.write("class", "class Size<A> { size: A → Nat }\nfn size<A: Size>(x: A) → Nat { A.size(x) }\n");
    p.write("one", "import class;\ninst fn a<A> → Size<A> { Size { size: λ x => 1 } }\n");
    p.write("two", "import class;\ninst fn b<A> → Size<A> { Size { size: λ x => 2 } }\n");
    let kind = |other| p.write("kind", &format!("import one;\nimport {other};\nstruct T {{ x: Nat }}\n"));
    p.write("mid", "import kind;\nimport two;\nimport empty;\n");
    p.write("top", "import class;\nimport mid;\nimport kind;\nfn found(t: T) → Nat { size(t) }\n");
    let check = |cache| {
        let found = if cache == "built" { p.run(|dir, files| build_files(dir, files), cache, "top") } else { p.run(|dir, files| check_files(dir, files), cache, "top") };
        found.map(|b| b.checked)
    };
    kind("two");
    for cache in ["cache", "built"] { assert!(check(cache).unwrap().contains("top")); }
    kind("empty");
    let conflict = "two instances of `Size<T>` fit here, `b` from `two` and `a` from `one`";
    for cache in ["none", "cache", "built"] { let e = check(cache).unwrap_err(); assert!(e.contains(conflict), "{e}"); }
    kind("two");
    assert!(check("cache").unwrap().is_empty());
}

#[test]
fn new_theorem_leaves_importers_and_facades_closed() {
    let p = Project::new("new-theorem-skip");
    p.write("base", "fn f(x: Nat) → Nat { Succ(x) }\nfn g(x: Nat) → Nat { x }\n");
    p.write("plain", "import base;\nfn h(x: Nat) → Nat { f(x) }\n");
    p.write("facade", "export import base;\nfn k(x: Nat) → Nat { g(x) }\n");
    p.write("selected", "import base::{f};\nfn m(x: Nat) → Nat { f(f(x)) }\n");
    p.write("top", "import plain;\nimport facade;\nimport selected;\ntheorem u(x: Nat): h(x) == Succ(x) { Refl() }\ntheorem v(x: Nat): k(x) == x { Refl() }\ntheorem w(x: Nat): m(x) == Succ(Succ(x)) { Refl() }\n");

    let first = p.check("top");
    assert_eq!(first.checked.len(), 5);

    // Adding an unused theorem to `base` must open and check ONLY `base`, leaving
    // plain importers, `export import` facades, and selective importers closed.
    p.write("base", "fn f(x: Nat) → Nat { Succ(x) }\nfn g(x: Nat) → Nat { x }\ntheorem unused(x: Nat): x == x { Refl() }\n");
    let after = p.check("top");
    assert_eq!(names(after.modules.keys()), ["base"]);
    assert_eq!(names(&after.checked), ["base"]);

    // Case-B updated receipts immediately hit Case A on the next run.
    let second = p.check("top");
    assert!(second.modules.is_empty() && second.checked.is_empty());
}

#[test]
fn new_unused_import_leaves_uninvolved_importers_closed() {
    let p = Project::new("new-import-skip");
    p.write("extra", "fn extra_fn → Nat { 9 }\n");
    p.write("base", "fn f(x: Nat) → Nat { Succ(x) }\n");
    p.write("mid", "import base;\nfn g(x: Nat) → Nat { f(x) }\n");
    p.write("top", "import mid;\ntheorem u(x: Nat): g(x) == Succ(x) { Refl() }\n");

    assert_eq!(p.check("extra").checked.len(), 1);
    assert_eq!(p.check("top").checked.len(), 3);

    // Adding an unused import to `base` checks only `base` and leaves `mid` and `top` closed.
    p.write("base", "import extra;\nfn f(x: Nat) → Nat { Succ(x) }\n");
    let after = p.check("top");
    assert_eq!(names(&after.checked), ["base"]);
    assert!(!after.modules.contains_key("mid"), "mid should stay closed: {:?}", after.modules.keys());
    assert!(!after.modules.contains_key("top"), "top should stay closed: {:?}", after.modules.keys());

    // Subsequent check hits Case A everywhere.
    let second = p.check("top");
    assert!(second.modules.is_empty() && second.checked.is_empty());
}

#[test]
fn glob_facade_clash_and_shadowing_still_invalidate_downstream() {
    // 1. Glob facade clash hides both conflicting names and must open downstream user.
    let p = Project::new("glob-clash");
    p.write("a", "fn x → Nat { 1 }\n");
    p.write("b", "fn y → Nat { 2 }\n");
    p.write("facade", "export import a;\nexport import b;\n");
    p.write("top", "import facade;\ntheorem t: x == 1 { Refl() }\n");
    assert_eq!(p.check("top").checked.len(), 4);

    p.write("b", "fn y → Nat { 2 }\nfn x → Nat { 1 }\n");
    let warm_err = p.run(|dir, files| check_files(dir, files), "cache", "top").unwrap_err();
    let cold_err = p.run(|dir, files| build_files(dir, files), "empty", "top").unwrap_err();
    assert_eq!(warm_err, cold_err);

    // Removing the clash restores the build.
    p.write("b", "fn y → Nat { 2 }\n");
    assert!(p.run(|dir, files| check_files(dir, files), "cache", "top").is_ok());

    // 2. Shadowing an imported reducible definition in an intermediate module.
    let q = Project::new("shadow-reducible");
    q.write("low", "fn f → Nat { 1 }\n");
    q.write("other", "import low;\nfn h → Nat { f }\n");
    q.write("mid", "import other;\n");
    q.write("top", "import mid;\ntheorem t: h == 1 { Refl() }\n");
    assert_eq!(q.check("top").checked.len(), 4);

    q.write("mid", "import other;\nfn f → Nat { 2 }\n");
    let warm = q.run(|dir, files| check_files(dir, files), "cache", "top");
    let cold = q.run(|dir, files| build_files(dir, files), "empty", "top");
    assert_eq!(warm.is_ok(), cold.is_ok());
}

