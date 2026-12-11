//! Every tutorial world under `web/worlds/` is a Heather file that checks,
//! and every level in it is playable: its reference solution solves it in
//! the session the page uses, and the body the editor starts from does not,
//! while showing the player a goal. The worlds form a graph by their imports
//! of one another, which the page shows in `web/worlds/order.txt`'s order.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use heather_web::{Session, parse_world, words_of};

fn worlds() -> Vec<(PathBuf, String)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../web/worlds");
    let mut out: Vec<_> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|entry| entry.expect("entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "hthr"))
        .map(|path| {
            let src = std::fs::read_to_string(&path).expect("world source");
            (path, src)
        })
        .collect();
    out.sort();
    assert!(!out.is_empty(), "no worlds in {}", dir.display());
    out
}

fn id(path: &Path) -> String {
    path.file_stem().expect("a world file's stem").to_string_lossy().into_owned()
}

/// A session holding every world as a module, by its id: how the page
/// gives a world the worlds it imports.
fn session_with_worlds(worlds: &[(PathBuf, String)]) -> Session {
    let mut session = Session::new();
    for (path, src) in worlds {
        session.set_file(&id(path), src);
    }
    session
}

#[test]
fn every_world_checks_as_a_whole() {
    let worlds = worlds();
    for (path, src) in &worlds {
        let report = session_with_worlds(&worlds).check_text("world", src);
        assert!(report.ok(), "{}: {report:#?}", path.display());
    }
}

#[test]
fn every_level_is_solved_by_its_solution_and_not_by_its_starter() {
    let worlds = worlds();
    for (path, src) in &worlds {
        let world = parse_world(src).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        assert!(!world.title.is_empty(), "{}: no `//! # title`", path.display());
        assert!(!world.levels.is_empty(), "{}: no levels", path.display());
        let mut session = session_with_worlds(&worlds);
        let mut names = BTreeSet::new();
        for level in &world.levels {
            let at = format!("{} level `{}`", path.display(), level.name);
            assert!(names.insert(level.name.clone()), "{at}: a second level of that name");
            let solved = session.check_level(level, &level.solution);
            assert!(solved.solved, "{at}: the reference solution does not solve it: {:#?}", solved.report);

            let start = session.check_level(level, &level.starter);
            assert!(!start.solved, "{at}: the starter body already solves it");
            if level.starter.contains('?') {
                let goals = start.report.errors().flat_map(|d| &d.goals).count();
                assert!(goals > 0, "{at}: the starter shows no goal: {:#?}", start.report);
                // The goal is located inside the body the player edits.
                let goal = start.report.errors().flat_map(|d| &d.goals).next().expect("a goal");
                assert!(goal.start.byte >= start.body_at.byte, "{at}: the goal is outside the body");
            }
        }
    }
}

/// A restriction names a word the world means: a word a level introduces
/// is one its reference solution, or a later one, writes, and a word a level forbids for
/// itself is one the world writes somewhere. A misspelled mark would
/// otherwise forbid nothing.
#[test]
fn every_restriction_names_a_word_the_world_writes() {
    for (path, src) in worlds() {
        let world = parse_world(&src).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let everywhere: Vec<String> = words_of(&src).into_iter().map(|(_, w)| w).collect();
        for (k, level) in world.levels.iter().enumerate() {
            let at = format!("{} level `{}`", path.display(), level.name);
            let from_here: Vec<String> =
                world.levels[k..].iter().flat_map(|l| words_of(&l.solution)).map(|(_, w)| w).collect();
            for word in &level.introduces {
                assert!(from_here.contains(word), "{at}: introduces `{word}`, which no solution from here on writes");
            }
            for (word, _) in level.forbidden.iter().filter(|(_, by)| by.is_none()) {
                assert!(everywhere.contains(word), "{at}: forbids `{word}`, which the world never writes");
            }
        }
    }
}

#[test]
fn a_body_using_a_word_before_its_level_is_refused_there() {
    let src = std::fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../web/worlds/natural_numbers.hthr"))
        .expect("natural numbers world");
    let world = parse_world(&src).expect("world");
    let level = world.levels.iter().find(|l| l.name == "add_succ").expect("add_succ");
    // The `match` proof checks, but `match` arrives with "Induction".
    let body = "match b {\n    Z => refl,\n    S(k) => refl,\n}";
    let mut session = Session::new();
    let solved = session.check_level(level, body);
    assert!(!solved.solved, "{:#?}", solved.report);
    let refusal = solved.report.errors().find(|d| d.message.contains("`match` is not available yet")).expect("the refusal");
    assert!(refusal.message.contains("\"Induction\""), "{}", refusal.message);
    assert_eq!(refusal.start.byte, solved.body_at.byte, "at the word");
    assert_eq!(solved.report.errors().count(), 1, "the proof itself checks: {:#?}", solved.report);
}

/// The graph: `order.txt` names every world once, each after the worlds it
/// imports (so the page's order is one a player can follow, and there is
/// no cycle), a world introduces no word a world it builds on, however
/// far back, introduced already, and no world has a library module's name.
#[test]
fn the_worlds_form_a_graph_in_the_listed_order() {
    let worlds = worlds();
    let order_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../web/worlds/order.txt");
    let order: Vec<String> = std::fs::read_to_string(&order_path)
        .expect("order.txt")
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(String::from)
        .collect();
    let parsed: BTreeMap<String, heather_web::World> = worlds
        .iter()
        .map(|(path, src)| (id(path), parse_world(src).unwrap_or_else(|e| panic!("{}: {e}", path.display()))))
        .collect();
    let ids: BTreeSet<&String> = parsed.keys().collect();
    // A world is a module of the page's session by its id, beside the
    // library's modules: the two must not share a name.
    let lib = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let mut dirs = vec![lib];
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(&dir).expect("lib dir").map(|e| e.expect("entry").path()) {
            if entry.is_dir() {
                dirs.push(entry);
            } else if entry.extension().is_some_and(|ext| ext == "hthr") {
                assert!(!ids.contains(&id(&entry)), "the world `{}` has a library module's name: {}", id(&entry), entry.display());
            }
        }
    }
    assert_eq!(order.iter().collect::<BTreeSet<_>>(), ids, "order.txt lists every world, and only worlds");
    assert_eq!(order.len(), ids.len(), "order.txt lists a world twice");

    // The worlds a world builds on, directly or through others.
    let mut before: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for (at, world_id) in order.iter().enumerate() {
        let mut under = BTreeSet::new();
        for import in &parsed[world_id].imports {
            if !parsed.contains_key(import) {
                continue; // a library module
            }
            assert!(order[..at].contains(import), "`{world_id}` imports `{import}`, which order.txt lists after it");
            under.insert(import.as_str());
            under.extend(before[import.as_str()].iter().copied());
        }
        before.insert(world_id, under);
    }
    for (world_id, under) in &before {
        for level in &parsed[*world_id].levels {
            for word in &level.introduces {
                for earlier in under {
                    let again = parsed[*earlier].levels.iter().any(|l| l.introduces.contains(word));
                    assert!(!again, "`{world_id}` introduces `{word}`, which `{earlier}`, a world it builds on, introduced");
                }
            }
        }
    }
}
