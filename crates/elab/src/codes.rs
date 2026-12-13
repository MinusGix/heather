//! Diagnostic codes: a readable `family/name` for every error and warning
//! (`docs/infrastructure/cli-design.md` §6.2).
//!
//! A code says roughly what happened, so a reader (a person, a script, an
//! agent) can branch on it without parsing the message, and `heather explain
//! <code>` has a page for it. The family comes first (`conv`, `resolve`,
//! `tactic`, …) so `lint/*` means what it looks like.
//!
//! Most elaboration errors are still built as free text (`ElabError::Elab`),
//! so this module classifies them: by variant where the variant says enough,
//! and otherwise by the message's opening words. Classification never changes
//! a message, and what no rule recognises is `elab/unclassified`, which is the
//! queue for the next rule (or for a `code` the error site sets itself, once
//! a site wants one its words do not show).

use heather_kernel::typing::TypeError;

use crate::diagnostics::{ElabError, Warning};
use crate::lint::Lint;

/// One code and what it means, in a line.
#[derive(Clone, Copy, Debug)]
pub struct Code {
    pub name: &'static str,
    pub summary: &'static str,
}

/// Every code the elaborator emits by a fixed name. `tactic/<tactic>` and
/// `lint/<lint>` are families of their own: [`TACTICS`] and [`Lint::ALL`].
pub const CODES: &[Code] = &[
    Code { name: "parse/syntax", summary: "the source does not parse" },
    Code { name: "conv/mismatch", summary: "the kernel found two types that do not convert" },
    Code { name: "kernel/out-of-fuel", summary: "the kernel's conversion ran out of its budget" },
    Code { name: "kernel/universe", summary: "the kernel refused a universe level" },
    Code { name: "kernel/refused", summary: "the kernel refused an elaborated declaration" },
    Code { name: "elab/type-mismatch", summary: "a term has a type other than the one expected where it stands" },
    Code { name: "elab/cannot-infer", summary: "an implicit argument could not be inferred" },
    Code { name: "elab/arity", summary: "a declaration given more or fewer arguments than it takes" },
    Code { name: "elab/unsolved-goals", summary: "a declaration left goals no `on` statement discharged" },
    Code { name: "elab/duplicate", summary: "a name, clause or arm is given twice" },
    Code { name: "elab/out-of-fuel", summary: "elaboration-time evaluation ran out of its budget" },
    Code { name: "elab/internal", summary: "an elaborator invariant failed: a bug in Heather, not in the file" },
    Code { name: "elab/unclassified", summary: "an elaboration error no code describes yet" },
    Code { name: "resolve/unbound", summary: "a name that nothing in scope declares" },
    Code { name: "resolve/ambiguous", summary: "a name that more than one declaration answers" },
    Code { name: "resolve/no-instance", summary: "no instance answers a class constraint" },
    Code { name: "termination/unproved", summary: "a recursion or loop whose measure is not shown to decrease" },
];

/// The tactics whose failures are `tactic/<name>` (underscores become
/// dashes: `bv_omega` is `tactic/bv-omega`). A message opening with one of
/// these, quoted (`` `omega` got stuck``) or as a prefix (`hgrind: goal not
/// closed`), is that tactic's report. A `by name(…)` failure is the named
/// tactic's whatever the name.
pub const TACTICS: &[&str] = &[
    "omega", "bv_omega", "bv_decide", "cutsat", "linarith", "nlinarith", "ring",
    "positivity", "norm_num", "trivial", "decide", "refl", "simp", "simp_only",
    "rewrite", "induct", "cases", "invert", "suffices", "within", "grind", "hgrind",
    "intervals", "mono", "sets", "search", "known",
];

/// `tactic/<name>`, with the name's underscores as dashes.
pub fn tactic_code(name: &str) -> String {
    format!("tactic/{}", name.replace('_', "-"))
}

/// Every code the elaborator can emit, fixed names first: the list
/// `heather explain` and `heather help --json` show.
pub fn all() -> Vec<(String, &'static str)> {
    let mut out: Vec<(String, &'static str)> =
        CODES.iter().map(|c| (c.name.to_string(), c.summary)).collect();
    out.extend(TACTICS.iter().map(|t| (tactic_code(t), "a tactic did not close its goal")));
    out.extend(Lint::ALL.iter().map(|l| (format!("lint/{}", l.name()), "a lint's warning")));
    out
}

impl ElabError {
    /// This error's code (module docs).
    pub fn code(&self) -> String {
        match self {
            ElabError::Parse(_) => "parse/syntax".into(),
            ElabError::Kernel { err, .. } => kernel_code(*err).into(),
            ElabError::UnsolvedGoals { .. } => "elab/unsolved-goals".into(),
            ElabError::Resolution { .. } => "resolve/no-instance".into(),
            ElabError::ArgSlotEscape { .. } => "elab/internal".into(),
            ElabError::Elab { msg, .. } => classify(msg),
        }
    }
}

impl Warning {
    /// `lint/<name>`.
    pub fn code(&self) -> String {
        format!("lint/{}", self.lint.name())
    }
}

/// What a kernel failure means, in words, for a refusal the elaborator has
/// no closer note for.
pub fn kernel_phrase(err: TypeError) -> &'static str {
    match err {
        TypeError::OutOfFuel => "a conversion ran out of its fuel before deciding",
        TypeError::NotConvertible => "a term's type does not convert to the type expected where it stands",
        TypeError::LevelMismatch => "a universe level is not the one expected",
        TypeError::IllFormedLevel => "a universe level is not well formed here",
        TypeError::UnboundLocalVar(_)
        | TypeError::UnboundGlobalVar(_)
        | TypeError::MisspelledGlobal(_)
        | TypeError::WrongGlobalBinding(_) => "the elaborated term names a binding that is not there (a bug in Heather)",
        TypeError::LayerMismatch => "a rule was used at a layer that does not admit it",
        TypeError::NotInferable => "a term in inference position has no type to infer",
        TypeError::UnderBox => "a checked spelling stands inside a quotation",
        TypeError::HeadMismatch => "the head of an application or projection does not have the type it needs",
        TypeError::UnivArityMismatch => "a list of universe arguments has the wrong length",
        TypeError::SubstMismatch => "a substitution does not match its contexts",
        TypeError::SignatureUnderUniverses => "a constant was committed with a universe variable in scope",
    }
}

fn kernel_code(err: TypeError) -> &'static str {
    match err {
        TypeError::NotConvertible | TypeError::HeadMismatch => "conv/mismatch",
        TypeError::OutOfFuel => "kernel/out-of-fuel",
        TypeError::LevelMismatch | TypeError::IllFormedLevel | TypeError::UnivArityMismatch => {
            "kernel/universe"
        }
        _ => "kernel/refused",
    }
}

/// The code of a free-text elaboration error, by its opening words.
pub fn classify(msg: &str) -> String {
    if let Some(tactic) = tactic_of(msg) {
        return tactic_code(tactic);
    }
    // The CLI's `--only` probe, refused for want of a stored prefix
    // (`crates/cli/src/semantic.rs`, `NoPreviousImage`): the run's request,
    // not the file's contents, so the CLI's `check` family.
    let code = if msg.starts_with("--only: ") {
        "check/only-no-image"
    } else if msg.starts_with("internal") {
        "elab/internal"
    } else if msg.starts_with("unbound name")
        || msg.starts_with("unknown type")
        || msg.contains("` has no meaning here: no constraint binder named it")
        || msg.contains("` is not a declared global")
        || msg.contains("` is not declared")
        || msg.contains("` is not reached from this module")
        || msg.starts_with('`') && (msg.contains("` has no field `") || msg.contains("` is not a constructor of `"))
    {
        "resolve/unbound"
    } else if msg.starts_with("no instance for") {
        "resolve/no-instance"
    } else if msg.contains("` is ambiguous here") {
        "resolve/ambiguous"
    } else if msg.starts_with("this has type") {
        "elab/type-mismatch"
    } else if msg.starts_with("could not infer") || msg.starts_with("cannot infer") {
        "elab/cannot-infer"
    } else if msg.starts_with('`') && arity(msg) {
        "elab/arity"
    } else if msg.starts_with("duplicate ") {
        "elab/duplicate"
    } else if msg.contains("must decrease the measure")
        || msg.contains("no measure was inferred")
        || msg.contains("with no measure may go round forever")
    {
        "termination/unproved"
    } else if msg.contains("ran out of fuel") || msg.starts_with("out of fuel") {
        "elab/out-of-fuel"
    } else {
        "elab/unclassified"
    };
    code.into()
}

/// `` `f` takes 2 argument(s), found 3 ``: a count of arguments, type
/// arguments, indices or fields against what was given.
fn arity(msg: &str) -> bool {
    let Some((_, rest)) = msg[1..].split_once("` takes ") else { return false };
    let rest = rest.strip_prefix("exactly ").unwrap_or(rest);
    let counted = rest.starts_with(|c: char| c.is_ascii_digit())
        || ["one ", "two ", "no "].iter().any(|w| rest.starts_with(w));
    counted
        && ["argument(s)", "index", "field(s)"].iter().any(|w| rest.contains(w))
}

/// The tactic a message reports for, if it opens as a tactic's report:
/// `` `by name(…)`: ``, `` `name` …`` or `name: …` (module docs).
fn tactic_of(msg: &str) -> Option<&str> {
    if let Some(rest) = msg.strip_prefix("`by ") {
        let end = rest.find(|c: char| !(c.is_alphanumeric() || c == '_'))?;
        return (end > 0).then(|| &rest[..end]);
    }
    let (name, rest) = match msg.strip_prefix('`') {
        Some(quoted) => quoted.split_once('`')?,
        None => msg.split_once(':')?,
    };
    let opens = msg.starts_with('`') && (rest.starts_with(' ') || rest.starts_with(':'))
        || !msg.starts_with('`') && rest.starts_with(' ');
    (opens && TACTICS.contains(&name)).then_some(name)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn messages_are_classified_by_their_opening_words() {
        let cases = [
            ("unbound name `nth`", "resolve/unbound"),
            ("unknown type `Bool`", "resolve/unbound"),
            ("`+` has no meaning here: no constraint binder named it (`<A: Monoid(+)>`)", "resolve/unbound"),
            ("no instance for `Add<Nat, …>` — the search:", "resolve/no-instance"),
            ("`x` is ambiguous here: inside a member of `T`", "resolve/ambiguous"),
            ("this has type `Nat`, but `Bool` is expected here", "elab/type-mismatch"),
            ("could not infer the implicit argument `A` of `id`", "elab/cannot-infer"),
            ("cannot infer the type argument `A` of `List` here — no argument of `Nil` determines it", "elab/cannot-infer"),
            ("`f` takes 2 argument(s), found 3", "elab/arity"),
            ("`Vec` takes 1 type argument(s), 2 given", "elab/arity"),
            ("`Fin` takes exactly one index", "elab/arity"),
            ("`Pair` has no field `third`", "resolve/unbound"),
            ("`Foo` is not a constructor of `Bar`", "resolve/unbound"),
            ("`lemma` is not a declared global", "resolve/unbound"),
            ("duplicate clause `decreases`", "elab/duplicate"),
            ("this recursive call must decrease the measure, and `n` was not shown to", "termination/unproved"),
            ("evaluating the tactic ran out of fuel or nesting depth", "elab/out-of-fuel"),
            ("internal: a malformed spine", "elab/internal"),
            ("--only: no stored image of module `m` over these dependencies", "check/only-no-image"),
            ("`omega` got stuck: no contradiction", "tactic/omega"),
            ("`bv_omega` exceeded the budget", "tactic/bv-omega"),
            ("`trivial` proves `True`, and this goal is not", "tactic/trivial"),
            ("hgrind: goal not closed", "tactic/hgrind"),
            ("norm_num: the goal is not a numeral claim", "tactic/norm-num"),
            ("`by grind_using(…)`: the tactic's result is not a term", "tactic/grind-using"),
            ("`refl` needs both sides to agree", "tactic/refl"),
            // Not tactics: an arbitrary quoted name, a prefix outside the list.
            ("`foo` is not a field of `Bar`", "elab/unclassified"),
            ("h: something", "elab/unclassified"),
            ("`omega`s are not a thing", "elab/unclassified"),
        ];
        for (msg, code) in cases {
            assert_eq!(classify(msg), code, "{msg}");
        }
    }

    #[test]
    fn codes_are_family_slash_name_in_dashed_lowercase() {
        for (code, _) in all() {
            let (family, name) = code.split_once('/').unwrap_or_else(|| panic!("{code}"));
            for part in [family, name] {
                assert!(
                    !part.is_empty()
                        && part.split('-').all(|w| !w.is_empty()
                            && w.chars().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit())),
                    "{code}"
                );
            }
        }
    }

    #[test]
    fn every_fixed_code_is_listed_once() {
        let all = all();
        for (i, (code, _)) in all.iter().enumerate() {
            assert!(all[..i].iter().all(|(c, _)| c != code), "{code} twice");
        }
    }
}
