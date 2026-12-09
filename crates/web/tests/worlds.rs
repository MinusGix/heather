//! Every tutorial world under `web/worlds/` is a Heather file that checks,
//! and every level in it is playable: its reference solution solves it in
//! the session the page uses, and the body the editor starts from does not,
//! while showing the player a goal.

use std::path::PathBuf;

use heather_web::{Session, parse_world};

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
