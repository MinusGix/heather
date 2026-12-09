//! What the info tree costs on a module that leans on the library: the same
//! check with it on and off (ignored: a measurement, not a property). Run
//! with `scripts/test -p heather-web --test info_cost -- --ignored --nocapture`.

use std::path::{Path, PathBuf};
use std::time::Instant;

use heather_web::Session;

fn library(session: &mut Session, dir: &Path) {
    for entry in std::fs::read_dir(dir).expect("dir") {
        let path = entry.expect("entry").path();
        if path.is_dir() {
            if !path.ends_with("_tests") {
                library(session, &path);
            }
        } else if path.extension().is_some_and(|ext| ext == "hthr") {
            let name = path.file_stem().unwrap().to_str().unwrap().to_string();
            session.set_file(&name, &std::fs::read_to_string(&path).unwrap());
        }
    }
}

#[test]
#[ignore]
fn info_tree_cost() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut session = Session::new();
    library(&mut session, &root.join("lib/std"));
    let src = std::fs::read_to_string(std::env::var("HEATHER_INFO_COST_FILE").map(PathBuf::from).unwrap_or(root.join("examples/readme/sums.hthr"))).unwrap();
    let report = session.check_text("main", &src);
    assert!(report.ok(), "{report:#?}");
    let mut best = [std::time::Duration::MAX; 2];
    let mut items = 0;
    for round in 0..16 {
        let on = round % 2 == 1;
        session.set_info_tree(on);
        let start = Instant::now();
        let report = session.check_text("main", &src);
        let took = start.elapsed();
        assert!(report.ok());
        best[on as usize] = best[on as usize].min(took);
        items = items.max(session.info_len());
    }
    eprintln!("info off: {:?}, on: {:?} ({items} items)", best[0], best[1]);
}
