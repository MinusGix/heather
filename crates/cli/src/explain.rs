//! `heather explain`: what a diagnostic code means (`docs/infrastructure/cli-design.md`
//! §6.2), from the pages in `docs/diagnostics/`, compiled in.
//!
//! A code's page is `docs/diagnostics/<family>/<name>.md` when it has one of
//! its own, else its family's `<family>/README.md`. `crates/cli/tests/explain.rs`
//! holds the table below to that directory and every code to a page.

use crate::args::{CliError, nearest};

/// Codes of `heather check`'s own requests (`check --only`, `--deny-axioms`).
pub const CHECK_CODES: &[(&str, &str)] = &[
    ("check/only-unmet", "`--only` named a declaration no module of the closure declares"),
    ("check/only-no-image", "`--only` (or a declaration target) found no stored image of the module to replay the rest from"),
    ("check/forbidden-axiom", "under `--deny-axioms`, a declaration depends on a user axiom"),
];

/// Codes of a run's stop (`crates/cli/src/rails.rs`): a resource rail, a
/// panic.
pub const STOP_CODES: &[(&str, &str)] = &[
    ("rail/cpu", "the run used its CPU time (exit 3)"),
    ("rail/memory", "an allocation was refused at the address-space limit (exit 3)"),
    ("internal/panic", "heather panicked: a bug in heather, to be filed (exit 4)"),
];

/// Every page: a code (`conv/mismatch`), a family (`conv`), or `README`,
/// the page about codes themselves.
pub const PAGES: &[(&str, &str)] = &[
    ("README", include_str!("../../../docs/diagnostics/README.md")),
    ("check", include_str!("../../../docs/diagnostics/check/README.md")),
    ("cli", include_str!("../../../docs/diagnostics/cli/README.md")),
    ("conv", include_str!("../../../docs/diagnostics/conv/README.md")),
    ("conv/mismatch", include_str!("../../../docs/diagnostics/conv/mismatch.md")),
    ("elab", include_str!("../../../docs/diagnostics/elab/README.md")),
    ("elab/arity", include_str!("../../../docs/diagnostics/elab/arity.md")),
    ("elab/internal", include_str!("../../../docs/diagnostics/elab/internal.md")),
    ("elab/type-mismatch", include_str!("../../../docs/diagnostics/elab/type-mismatch.md")),
    ("elab/unclassified", include_str!("../../../docs/diagnostics/elab/unclassified.md")),
    ("elab/unsolved-goals", include_str!("../../../docs/diagnostics/elab/unsolved-goals.md")),
    ("internal", include_str!("../../../docs/diagnostics/internal/README.md")),
    ("kernel", include_str!("../../../docs/diagnostics/kernel/README.md")),
    ("kernel/out-of-fuel", include_str!("../../../docs/diagnostics/kernel/out-of-fuel.md")),
    ("lint", include_str!("../../../docs/diagnostics/lint/README.md")),
    ("load", include_str!("../../../docs/diagnostics/load/README.md")),
    ("parse", include_str!("../../../docs/diagnostics/parse/README.md")),
    ("rail", include_str!("../../../docs/diagnostics/rail/README.md")),
    ("resolve", include_str!("../../../docs/diagnostics/resolve/README.md")),
    ("resolve/no-instance", include_str!("../../../docs/diagnostics/resolve/no-instance.md")),
    ("resolve/unbound", include_str!("../../../docs/diagnostics/resolve/unbound.md")),
    ("tactic", include_str!("../../../docs/diagnostics/tactic/README.md")),
    ("tactic/omega", include_str!("../../../docs/diagnostics/tactic/omega.md")),
    ("termination", include_str!("../../../docs/diagnostics/termination/README.md")),
    ("termination/unproved", include_str!("../../../docs/diagnostics/termination/unproved.md")),
];

/// Every code `heather` can emit by a fixed name, with what it means in a
/// line: the elaborator's (`heather_elab::codes`), the loader's, `check`'s
/// own, and the command line's. `tactic/<name>` is open beyond the tactics
/// listed: a `by name(…)` failure is the named tactic's.
pub fn codes() -> Vec<(String, &'static str)> {
    let mut out = heather_elab::codes::all();
    for list in [crate::loader::LOAD_CODES, CHECK_CODES, STOP_CODES, crate::args::help::CODES] {
        out.extend(list.iter().map(|(code, about)| (code.to_string(), *about)));
    }
    out
}

fn page(key: &str) -> Option<&'static str> {
    PAGES.iter().find(|(k, _)| *k == key).map(|(_, text)| *text)
}

/// The page `heather explain <code>` prints, or the refusal of a code that
/// names nothing.
pub fn explain(code: &str) -> Result<String, CliError> {
    let codes = codes();
    let family = code.split('/').next().unwrap_or(code).trim_end_matches('/');
    if !code.contains('/') || code.ends_with('/') {
        if family != "README" && let Some(text) = page(family) {
            return Ok(text.to_string());
        }
    } else if let Some(text) = page(code) {
        return Ok(text.to_string());
    } else if let Some((_, about)) = codes.iter().find(|(c, _)| c == code) {
        return Ok(format!("{code}: {about}\n\n{}", page(family).unwrap_or("")));
    } else if family == "tactic" && valid_name(&code["tactic/".len()..]) {
        return Ok(format!("{code}: the report of the tactic `{}`\n\n{}", &code["tactic/".len()..].replace('-', "_"), page("tactic").unwrap_or("")));
    }
    let mut err = CliError::new("cli/unknown-code", format!("no diagnostic code `{code}`"));
    let families = PAGES.iter().map(|(k, _)| *k).filter(|k| !k.contains('/') && *k != "README");
    if let Some(near) = nearest(code, codes.iter().map(|(c, _)| c.as_str()).chain(families)) {
        err.helps.push(format!("did you mean `heather explain {near}`?"));
    }
    err.notes.push("`heather explain` lists every code".into());
    Err(err)
}

fn valid_name(name: &str) -> bool {
    !name.is_empty() && name.split('-').all(|w| !w.is_empty() && w.chars().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_'))
}

/// `heather explain` with no code: every code, by family, with its line.
pub fn list() -> String {
    let codes = codes();
    let width = codes.iter().map(|(c, _)| c.len()).filter(|n| *n <= 28).max().unwrap_or(0) + 2;
    let mut out = String::from(
        "Every diagnostic carries a code, `family/name`; `heather explain <code>` prints its page.\n",
    );
    let mut family = "";
    for (code, about) in &codes {
        let this = code.split('/').next().unwrap_or("");
        if this != family {
            family = this;
            out.push('\n');
        }
        if code.len() + 2 > width {
            out.push_str(&format!("  {code}\n  {:width$}{about}\n", ""));
        } else {
            out.push_str(&format!("  {code:width$}{about}\n"));
        }
    }
    out.push_str("\n`tactic/<name>` is any tactic's report; `by name(…)` failures are `tactic/<name>` too.\n");
    out
}
