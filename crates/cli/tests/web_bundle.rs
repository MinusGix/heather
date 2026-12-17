//! `heather web-bundle`'s output, loaded into the page's session natively
//! (`crates/web/src/images.rs`, `issues/wasm-library-images.md`): the images
//! `heather check --cache` stored are replayed in place of elaborating their
//! modules, moved into the session's world when it is not the one they were
//! built over, and refused (the source is checked instead) when they are not
//! images of the source the session holds.

use std::path::{Path, PathBuf};
use std::process::Command;

use heather_web::Session;

fn scratch(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("heather-web-bundle-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn heather(cwd: &Path, args: &[&str]) {
    let out = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(cwd).args(args).output().expect("run heather");
    assert!(
        out.status.success(),
        "heather {args:?}:\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// A bundled module: its name, source, image and resolved imports.
type Bundled = (String, String, Option<Vec<u8>>, Vec<String>);

/// `check --cache` the roots, bundle their closures, and return the
/// bundle's modules.
fn bundle(cwd: &Path, out: &Path, search: &[&str], roots: &[&str]) -> Vec<Bundled> {
    let store = out.with_extension("store");
    let store = store.to_str().unwrap();
    let mut flags: Vec<&str> = search.iter().flat_map(|dir| ["-L", *dir]).collect();
    flags.extend(["--cache-dir", store]);
    let mut check = vec!["check", "--limits", "dev,cpu=600", "--cache"];
    check.extend(&flags);
    check.extend(roots);
    heather(cwd, &check);
    let out_dir = out.to_str().unwrap();
    let mut web = vec!["web-bundle", "--limits", "dev", "-o", out_dir];
    web.extend(&flags);
    web.extend(roots);
    heather(cwd, &web);

    // The manifest is one module a line (`web_bundle.rs` writes it so).
    let manifest = std::fs::read_to_string(out.join("library.json")).unwrap();
    let field = |line: &str, key: &str| -> Option<String> {
        let rest = line.split_once(&format!("\"{key}\": "))?.1;
        rest.strip_prefix('"').map(|r| r[..r.find('"').unwrap()].to_string())
    };
    manifest
        .lines()
        .filter_map(|line| {
            let name = field(line, "name")?;
            let source = std::fs::read_to_string(out.join(field(line, "source")?)).unwrap();
            let image = field(line, "image").map(|path| std::fs::read(out.join(path)).unwrap());
            let list = line.split_once("\"imports\": [")?.1.split_once(']')?.0;
            let imports = list.split(',').map(|m| m.trim().trim_matches('"').to_string()).filter(|m| !m.is_empty()).collect();
            Some((name, source, image, imports))
        })
        .collect()
}

fn session(modules: &[Bundled], with_images: bool) -> Session {
    let mut session = Session::new();
    for (name, source, image, imports) in modules {
        session.set_file(name, source);
        session.set_imports(name, imports.clone());
        if let (true, Some(image)) = (with_images, image) {
            session.set_image(name, image.clone());
        }
    }
    session
}

fn replayed(session: &Session) -> Vec<&str> {
    session.loads().iter().filter(|load| load.replayed).map(|load| load.module.as_str()).collect()
}

fn refusal<'s>(session: &'s Session, module: &str) -> Option<&'s str> {
    session.loads().iter().find(|load| load.module == module)?.refused.as_deref()
}

const A: &str = "inductive Two { One, Other }

fn flip(t: Two) → Two {
    match t {
        One => Other,
        Other => One,
    }
}

theorem flip_flip(t: Two): flip(flip(t)) = t {
    match t {
        One => refl,
        Other => refl,
    }
}
";
const B: &str = "import a;

fn twice(t: Two) → Two { flip(flip(t)) }

theorem twice_id(t: Two): twice(t) = t { flip_flip(t) }
";
const C: &str = "import a;

fn other_of(t: Two) → Two { flip(t) }

theorem other_twice(t: Two): other_of(other_of(t)) = t { flip_flip(t) }
";
const D: &str = "import a;
import b;
import c;

theorem both(t: Two): twice(other_of(other_of(t))) = t {
    rewrite other_twice(t);
    twice_id(t)
}
";
const ROOT: &str = "import a;
import b;
import c;
import d;

theorem uses(t: Two): twice(other_of(other_of(t))) = t { both(t) }
";

fn library(tag: &str) -> (PathBuf, Vec<Bundled>) {
    let dir = scratch(tag);
    let lib = dir.join("lib");
    std::fs::create_dir_all(&lib).unwrap();
    for (name, src) in [("a", A), ("b", B), ("c", C), ("d", D)] {
        std::fs::write(lib.join(format!("{name}.hthr")), src).unwrap();
    }
    let modules = bundle(&dir, &dir.join("bundle"), &["lib"], &["lib/d.hthr"]);
    (dir, modules)
}

#[test]
fn a_bundle_replays_its_images_moving_the_ones_built_over_another_world() {
    let (dir, modules) = library("replays");
    let names: Vec<&str> = modules.iter().map(|(n, _, _, _)| n.as_str()).collect();
    assert_eq!(names, ["a", "b", "c", "d"]);
    assert!(modules.iter().all(|(_, _, image, _)| image.is_some()), "every module has an image");

    let mut from_source = session(&modules, false);
    let report = from_source.check_text("main", ROOT);
    assert!(report.ok(), "{report:?}");
    assert!(replayed(&from_source).is_empty());

    // `c` was built over `a` alone and sits after `b` here: it is moved.
    let mut from_images = session(&modules, true);
    let report = from_images.check_text("main", ROOT);
    assert!(report.ok(), "{report:?}");
    assert_eq!(replayed(&from_images), ["a", "b", "c", "d"], "{:?}", from_images.loads());
    // And what the buffer sees is what it saw from source.
    assert_eq!(from_images.check_text("main", "import a;\ntheorem nope(): One = Other { refl }\n").ok(), false);
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn an_image_of_other_source_is_refused_and_the_source_checked() {
    let (dir, mut modules) = library("stale");
    // The session shows `c` edited since the bundle was built.
    modules[2].1.push_str("\n// edited\n");
    let mut session = session(&modules, true);
    let report = session.check_text("main", ROOT);
    assert!(report.ok(), "{report:?}");
    assert_eq!(refusal(&session, "c"), Some("it is not an image of this source"), "{:?}", session.loads());
    // `d` was built over the `c` of its image, which this world does not hold.
    assert!(refusal(&session, "d").is_some_and(|why| why.contains("`c`")), "{:?}", session.loads());
    assert_eq!(replayed(&session), ["a", "b"]);
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn a_damaged_image_is_refused_and_the_source_checked() {
    let (dir, mut modules) = library("damaged");
    let image = modules[1].2.as_mut().unwrap();
    let middle = image.len() / 2;
    image[middle] ^= 0x55;
    let mut session = session(&modules, true);
    let report = session.check_text("main", ROOT);
    assert!(report.ok(), "{report:?}");
    assert!(refusal(&session, "b").is_some_and(|why| why.contains("decode")), "{:?}", session.loads());
    assert_eq!(replayed(&session), ["a", "c"]);
    let _ = std::fs::remove_dir_all(dir);
}

/// The standard library, as a page would ship it: `sorting`'s closure.
#[test]
fn the_sorting_closure_replays_images_and_checks_mutual_imports() {
    let dir = scratch("std");
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap();
    let modules = bundle(&repo, &dir.join("bundle"), &[], &["lib/std/data/sorting.hthr"]);
    assert!(modules.len() > 10);
    assert!(modules.iter().any(|(_, _, image, _)| image.is_some()));
    let names: Vec<_> = modules.iter().map(|m| m.0.as_str()).collect();
    let edges: Vec<Vec<_>> = modules.iter().map(|m| m.3.iter().map(|d| {
        names.iter().position(|n| n == d).unwrap()
    }).collect()).collect();
    let groups = heather_cli::loader::tarjan_sccs(names.len(), &edges, &names);
    let group = |name: &str| groups.iter().position(|g| g.iter().any(|&i| names[i] == name)).unwrap();
    // The checker publishes standalone images for the acyclic prefix.
    // A cycle downstream must not cost us any of those images.
    let mut standalone = vec![false; names.len()];
    for members in &groups {
        if let [i] = members.as_slice() && edges[*i].iter().all(|&d| d == *i || standalone[d]) {
            standalone[*i] = true;
            assert!(modules[*i].2.is_some(), "missing image for {}", names[*i]);
        }
    }

    // As the page starts: the manifest's imports alone. The first check
    // names every module the buffer needs, at once and in dependency order.
    let mut session = Session::new();
    for (name, _, _, imports) in &modules {
        session.set_imports(name, imports.clone());
    }
    let buffer = "import sorting;\ntheorem t(): Zero = Zero { refl }\n";
    let report = session.check_text("main", buffer);
    let mut all: Vec<&str> = modules.iter().map(|(name, _, _, _)| name.as_str()).collect();
    let mut missing: Vec<&str> = report.missing.iter().map(String::as_str).collect();
    for (at, name) in missing.iter().enumerate() {
        let (_, _, _, imports) = modules.iter().find(|(n, _, _, _)| n == name).unwrap();
        assert!(imports.iter().all(|i| group(i) == group(name) || missing[..at].contains(&i.as_str())), "`{name}` before its imports: {missing:?}");
    }
    all.sort_unstable();
    missing.sort_unstable();
    assert_eq!(missing, all, "the bundle is sorting's closure");

    // The page fetches them. Every available image must replay.
    for (name, source, image, _) in &modules {
        session.set_file(name, source);
        if let Some(bytes) = image { session.set_image(name, bytes.clone()); }
    }
    let report = session.check_text("main", buffer);
    assert!(report.ok(), "{report:?}");
    assert_eq!(session.loads().len(), modules.len());
    for (name, _, image, _) in &modules {
        let load = session.loads().iter().find(|l| &l.module == name).unwrap();
        assert_eq!(load.replayed, image.is_some(), "{load:?}");
    }
    assert!(session.verify(&report.modules[..report.modules.len() - 1]).verified);
    let _ = std::fs::remove_dir_all(dir);
}

/// A bundle's files are named by their bytes, so a browser may keep them:
/// a module whose source changes gets new names, the others keep theirs.
#[test]
fn bundled_files_are_named_by_their_bytes() {
    let (dir, _) = library("names");
    let files = |out: &Path| -> Vec<String> {
        let manifest = std::fs::read_to_string(out.join("library.json")).unwrap();
        manifest
            .split('"')
            .filter(|part| part.starts_with("sources/") || part.starts_with("images/"))
            .map(str::to_string)
            .collect()
    };
    let before = files(&dir.join("bundle"));
    assert_eq!(before.len(), 8, "{before:?}");
    for file in &before {
        let stem = file.rsplit_once('.').unwrap().0;
        let hash = stem.rsplit_once('.').unwrap().1;
        assert!(hash.len() == 16 && hash.bytes().all(|b| b.is_ascii_hexdigit()), "{file}");
    }
    std::fs::write(dir.join("lib/d.hthr"), format!("{D}\n// edited\n")).unwrap();
    bundle(&dir, &dir.join("bundle2"), &["lib"], &["lib/d.hthr"]);
    let after = files(&dir.join("bundle2"));
    let changed: Vec<&String> = after.iter().filter(|file| !before.contains(file)).collect();
    assert!(changed.len() == 2 && changed.iter().all(|file| file.contains("/d.")), "{changed:?}");
    let _ = std::fs::remove_dir_all(dir);
}

/// The page's fast answer and its check: a session that trusts its images
/// replays them without the kernel and says which it trusted; another
/// session verifies those modules with the re-check. A refused image is
/// never verified.
#[test]
fn trusted_images_are_listed_and_verified_elsewhere() {
    let (dir, modules) = library("trust");
    let mut fast = session(&modules, true);
    fast.set_trust_images(true);
    let report = fast.check_text("main", ROOT);
    assert!(report.ok(), "{report:?}");
    assert_eq!(report.trusted, ["a", "b", "c", "d"]);
    assert!(fast.loads().iter().all(|load| load.trusted));
    // What the buffer sees does not depend on trust.
    assert_eq!(fast.check_text("main", "import a;\ntheorem nope(): One = Other { refl }\n").ok(), false);

    let closure: Vec<String> = report.modules[..report.modules.len() - 1].to_vec();
    let mut verifier = session(&modules, true);
    let verification = verifier.verify(&closure);
    assert!(verification.verified, "{verification:?}");
    assert!(verification.loads.iter().all(|load| load.replayed && !load.trusted));

    // Trust switched off: the trusted prefix is not reused.
    fast.set_trust_images(false);
    assert!(fast.check_text("main", ROOT).trusted.is_empty());

    // An image of another source is refused, so its modules are not verified.
    let mut stale = modules.clone();
    stale[2].1.push_str("\n// edited\n");
    let verification = session(&stale, true).verify(&closure);
    assert!(!verification.verified, "{verification:?}");
    // And a module the session knows only by its manifest entry is missing.
    let mut empty = heather_web::Session::new();
    empty.set_imports("a", Vec::new());
    assert_eq!(empty.verify(&["a".to_string()]).missing, ["a"]);
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn mutually_importing_sources_check_together_and_report_the_failing_member() {
    let dir = scratch("cycle");
    std::fs::write(dir.join("a.hthr"), "import b; fn answer() -> Nat { other() }").unwrap();
    std::fs::write(dir.join("b.hthr"), "import a; fn other() -> Nat { 7 }").unwrap();
    let modules = bundle(&dir, &dir.join("bundle"), &["."], &["a.hthr"]);
    assert_eq!(modules.len(), 2);
    let mut session = session(&modules, true);
    let src = "import a; theorem ok(): answer() = 7 { refl }";
    let report = session.check_text("main", src);
    assert!(report.ok(), "{report:?}");
    assert!(replayed(&session).is_empty());
    session.set_file("b", "import a; fn other() -> Nat { missing() }");
    let report = session.check_text("main", src);
    assert!(!report.ok() && report.diagnostics[0].message.contains("missing"), "{report:?}");
    let _ = std::fs::remove_dir_all(dir);
}
