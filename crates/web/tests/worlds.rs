//! Every tutorial world under `web/worlds/` is a Heather file that checks,
//! and every level in it is playable: its reference solution solves it in
//! the session the page uses, and the body the editor starts from does not,
//! while showing the player a goal.

use std::path::PathBuf;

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

#[test]
fn every_world_checks_as_a_whole() {
    for (path, src) in worlds() {
        let report = Session::new().check_text("world", &src);
        assert!(report.ok(), "{}: {report:#?}", path.display());
    }
}

#[test]
fn every_level_is_solved_by_its_solution_and_not_by_its_starter() {
    for (path, src) in worlds() {
        let world = parse_world(&src).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        assert!(!world.title.is_empty(), "{}: no `//! # title`", path.display());
        assert!(!world.levels.is_empty(), "{}: no levels", path.display());
        let mut session = Session::new();
        let mut names = std::collections::BTreeSet::new();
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
