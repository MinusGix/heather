//! A receipt is only a shortcut. After any edit, a check that uses receipts
//! accepts and refuses the same files, for the same reason, and elaborates
//! the same modules as one that opens everything. So does one that has no
//! cache at all.
use heather_k1_modules::{Build, build_files, check_files, files};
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
        bytes[40] ^= 1;
        fs::write(path, bytes).unwrap();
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
