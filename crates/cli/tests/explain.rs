//! `heather explain` and `docs/diagnostics/`: every code the compiler can
//! emit has a page (its own or its family's), every page is compiled in, and
//! every page of a code names one that exists.

use std::path::{Path, PathBuf};
use std::process::Command;

use heather_cli::explain::{PAGES, codes, explain};

fn diagnostics_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/diagnostics")
}

/// The page keys the directory holds: `README`, a family, or a code.
fn pages_on_disk() -> Vec<String> {
    let mut keys = Vec::new();
    let root = diagnostics_dir();
    let mut stack = vec![root.clone()];
    while let Some(dir) = stack.pop() {
        for entry in std::fs::read_dir(&dir).expect("read docs/diagnostics") {
            let path = entry.expect("entry").path();
            if path.is_dir() {
                stack.push(path);
                continue;
            }
            let rel = path.strip_prefix(&root).unwrap().to_string_lossy().replace('\\', "/");
            let key = match rel.strip_suffix("/README.md") {
                Some(family) => family.to_string(),
                None if rel == "README.md" => "README".to_string(),
                None => rel.strip_suffix(".md").unwrap_or_else(|| panic!("not a page: {rel}")).to_string(),
            };
            keys.push(key);
        }
    }
    keys.sort();
    keys
}

#[test]
fn every_page_is_compiled_in() {
    let mut compiled: Vec<String> = PAGES.iter().map(|(k, _)| k.to_string()).collect();
    compiled.sort();
    assert_eq!(
        compiled,
        pages_on_disk(),
        "crates/cli/src/explain.rs's PAGES and docs/diagnostics/ list different pages"
    );
}

#[test]
fn every_code_has_a_page_and_every_page_a_code() {
    let codes = codes();
    for (code, _) in &codes {
        let page = explain(code).unwrap_or_else(|e| panic!("{code}: {}", e.render()));
        assert!(page.len() > 100, "{code}: {page}");
        let family = code.split('/').next().unwrap();
        assert!(PAGES.iter().any(|(k, _)| *k == family), "the family `{family}` has no README page");
    }
    for (key, text) in PAGES {
        let heading = text.lines().next().unwrap_or("");
        match key.split_once('/') {
            Some(_) => {
                assert!(codes.iter().any(|(c, _)| c == key), "docs/diagnostics/{key}.md is the page of no code");
                assert_eq!(heading, format!("# {key}"), "{key}");
            }
            None if *key == "README" => assert_eq!(heading, "# Diagnostic codes"),
            None => assert!(heading.starts_with(&format!("# {key}: ")), "{key}: {heading}"),
        }
    }
}

#[test]
fn the_tactic_family_is_open() {
    let page = explain("tactic/grind-using").expect("any tactic's report");
    assert!(page.starts_with("tactic/grind-using: the report of the tactic `grind_using`\n\n# tactic:"), "{page}");
    assert!(explain("tactic/").is_ok(), "the family itself");
    assert!(explain("tactic/Bad_Name").is_err());
}

fn heather(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_heather")).args(args).output().expect("run heather")
}

#[test]
fn explain_prints_a_page_or_refuses_with_a_suggestion() {
    let out = heather(&["explain", "conv/mismatch"]);
    assert_eq!(out.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&out.stdout).starts_with("# conv/mismatch\n"));
    let out = heather(&["explain", "lint/nested-rewrite"]);
    assert_eq!(out.status.code(), Some(0));
    let page = String::from_utf8_lossy(&out.stdout);
    assert!(page.starts_with("lint/nested-rewrite: a lint's warning\n\n# lint: warnings"), "{page}");
    let out = heather(&["explain", "conv/mismach"]);
    assert_eq!(out.status.code(), Some(2));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.starts_with("error[cli/unknown-code]: no diagnostic code `conv/mismach`\n"), "{err}");
    assert!(err.contains("did you mean `heather explain conv/mismatch`?"), "{err}");
    let out = heather(&["explain"]);
    assert_eq!(out.status.code(), Some(0));
    let list = String::from_utf8_lossy(&out.stdout);
    for (code, _) in codes() {
        assert!(list.contains(&code), "the list leaves out {code}");
    }
}
