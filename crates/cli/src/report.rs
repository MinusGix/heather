//! What a `heather check` run reports, as events, and the three ways of
//! printing them (`docs/infrastructure/cli-design.md` §6).
//!
//! A run is a sequence of events: notices (a cache throwing a file away, a
//! stale image replayed), diagnostics (each with a `family/name` code), one
//! verdict per target named on the command line (the assurance record: what
//! the `ok` line says, typed), and an end. [`Reporter`] receives them and
//! renders them as the run goes, so a run stopped by a rail has already
//! printed everything that finished:
//!
//! - **human**: what `heather check` has always printed. Diagnostics and
//!   notices on stderr, `ok` lines on stdout, colour only on a terminal.
//! - **short**: one line per diagnostic and one per target, on stdout; the
//!   cheapest rendering for a reader with little room.
//! - **json**: one JSON object per line on stdout (`"v":1`), each with an
//!   `"event"`; the `heather-events` schema.
//!
//! A format never changes a verdict or an exit code, only how it is printed.
//! The process and the daemon (`daemon.rs`) report through the same code,
//! so the two cannot drift apart in what they say.

use std::io::Write;

use heather_cli::args::json;
use heather_elab::{ElabError, Warning};

use crate::color;

/// How a run is printed (`--format`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Format {
    #[default]
    Human,
    Short,
    Json,
}

impl Format {
    pub(crate) fn parse(s: &str) -> Result<Format, String> {
        match s {
            "human" => Ok(Format::Human),
            "short" => Ok(Format::Short),
            "json" => Ok(Format::Json),
            _ => Err(format!("`--format` takes `human`, `short` or `json`, not `{s}`")),
        }
    }
}

/// The version of the event schema, in every event (`"v"`).
pub(crate) const EVENTS_VERSION: usize = 1;

/// The assurance record of one target: everything its `ok` line says,
/// typed, plus what the line leaves to the notices above it.
pub(crate) struct Verdict<'a> {
    /// The target as the command line spelled it.
    pub path: &'a str,
    pub ok: bool,
    /// `--only`: the run elaborated just these declarations.
    pub only: bool,
    /// Declarations elaborated for `--only`.
    pub forced_items: usize,
    /// Declarations replayed after an edit (`--cache`) or for `--only`.
    pub replayed_items: usize,
    /// Refusals `// expect-error` directives expected, and got.
    pub expected_refusals: usize,
    /// `--cache`: what the stores answered. `None` for a run without one,
    /// whose every declaration faced this process's kernel.
    pub cache: Option<CacheCounts>,
    /// `--accept-stale-images`: images of another build may be replayed.
    pub stale_images: bool,
    /// `--only` and declaration targets: each named declaration
    /// (`module::name`) and how it fared on its own (`ok`, `failed`,
    /// `not-checked`, `not-found`), which a failed module's verdict does not
    /// say by itself.
    pub decls: Vec<(String, &'static str)>,
    /// Distinct axioms reached by proved or computing declarations in the
    /// checked target (sorted). Always surfaced on `ok` verdicts even when
    /// `--deny-axioms` is not set.
    pub axioms: Vec<String>,
}

/// The cache's share of a verdict.
pub(crate) struct CacheCounts {
    pub kernel_checked: usize,
    pub from_cache: usize,
    pub modules_replayed: usize,
    /// Modules moved onto a changed dependency world.
    pub relocated: usize,
    /// Replays a stored verdict vouched for whole.
    pub vouched_whole: usize,
    /// Modules the daemon answered from memory.
    pub resident: usize,
    /// Tactic-only modules skipped via header peek.
    pub deferred_tactic_modules: usize,
    /// True when every cache hit for this verdict came from the read-only
    /// shipped toolchain cache (`<exe>/../share/heather/cache`), with no hits
    /// from the writable user cache.
    pub stdlib_cache: bool,
}

fn plural(n: usize, one: &str, many: &str) -> String {
    format!("{n} {}", if n == 1 { one } else { many })
}

impl Verdict<'_> {
    /// The status word and its qualifier, as the `ok` line opens: `ok`,
    /// `ok (stdlib cache)`, `ok (cache)`, `ok (only)`, `FAILED`. The bare `ok`
    /// is reserved for an unqualified full check, which is why a gate can
    /// demand it.
    pub(crate) fn headline(&self) -> &'static str {
        match (self.ok, self.only, &self.cache) {
            (false, _, _) => "FAILED",
            (true, true, _) => "ok (only)",
            (true, false, Some(c)) if c.stdlib_cache => "ok (stdlib cache)",
            (true, false, Some(_)) => "ok (cache)",
            (true, false, None) => "ok",
        }
    }

    /// What follows the headline on the human `ok` line, from ` — ` on.
    fn detail(&self) -> String {
        let refusals = match self.expected_refusals {
            0 => String::new(),
            n => format!(", {} matched", plural(n, "expected refusal", "expected refusals")),
        };
        let axioms = if self.ok && !self.axioms.is_empty() {
            format!(", uses {}: {}", if self.axioms.len() == 1 { "axiom" } else { "axioms" }, self.axioms.join(", "))
        } else {
            String::new()
        };
        if self.only {
            // Reserved wording, like `(cache)`: a `--only` run never reads
            // as a check of the module (`docs/infrastructure/check-only-design.md` §3).
            return format!(
                " — {} elaborated for --only, {} replayed{refusals}{axioms}",
                plural(self.forced_items, "declaration", "declarations"),
                self.replayed_items,
            );
        }
        match &self.cache {
            Some(c) => {
                // Modules moved onto a changed world are replays too, and said
                // so only when there are any
                // (`docs/infrastructure/module-interface-cutoff-design.md`); a replay a
                // stored verdict vouched for whole asked nothing about its
                // declarations (`docs/infrastructure/module-dag-design.md` §13).
                let mut extra = String::new();
                if c.relocated > 0 {
                    extra.push_str(&format!(" ({} moved onto a changed dependency world)", c.relocated));
                }
                if c.vouched_whole > 0 {
                    extra.push_str(&format!(" ({} vouched for whole)", c.vouched_whole));
                }
                if c.resident > 0 {
                    extra.push_str(&format!(" ({} resident)", c.resident));
                }
                if c.deferred_tactic_modules > 0 {
                    extra.push_str(&format!(" ({} tactic-only skipped)", c.deferred_tactic_modules));
                }
                format!(
                    " — {} kernel-checked, {} accepted from cache, {} replayed{extra}, {} replayed after an edit{refusals}{axioms}",
                    plural(c.kernel_checked, "declaration", "declarations"),
                    c.from_cache,
                    plural(c.modules_replayed, "semantic module", "semantic modules"),
                    plural(self.replayed_items, "declaration", "declarations"),
                )
            }
            // A green line that leaned on directives or axioms says so, so it
            // never reads like a completely axiom-free, directive-free check.
            None if !refusals.is_empty() || !axioms.is_empty() => format!(" — {}", &format!("{refusals}{axioms}")[2..]),
            None => String::new(),
        }
    }

    fn json(&self, errors: usize, warnings: usize, hidden: usize, served_by: &str) -> String {
        let cache = match &self.cache {
            None => json::null(),
            Some(c) => json::object(&[
                ("kernel_checked", json::number(c.kernel_checked)),
                ("from_cache", json::number(c.from_cache)),
                ("modules_replayed", json::number(c.modules_replayed)),
                ("relocated", json::number(c.relocated)),
                ("vouched_whole", json::number(c.vouched_whole)),
                ("resident", json::number(c.resident)),
                ("deferred_tactic_modules", json::number(c.deferred_tactic_modules)),
            ]),
        };
        json::object(&[
            ("v", json::number(EVENTS_VERSION)),
            ("event", json::string("verdict")),
            ("path", json::string(self.path)),
            ("status", json::string(if self.ok { "ok" } else { "failed" })),
            ("headline", json::string(self.headline())),
            ("line", json::string(&self.human_line(false))),
            ("only", json::bool(self.only)),
            ("forced_items", json::number(self.forced_items)),
            ("replayed_items", json::number(self.replayed_items)),
            ("expected_refusals", json::number(self.expected_refusals)),
            ("cache", cache),
            ("images", json::string(if self.stale_images { "accept-stale" } else { "exact" })),
            ("env", weakening_env()),
            ("z", z_json()),
            ("errors", json::number(errors)),
            ("warnings", json::number(warnings)),
            // Imported modules' warnings, recorded but not printed (`--all-warnings`).
            ("hidden_warnings", json::number(hidden)),
            (
                "decls",
                json::array(self.decls.iter().map(|(n, st)| {
                    json::object(&[("name", json::string(n)), ("status", json::string(st))])
                })),
            ),
            ("axioms", json::array(self.axioms.iter().map(|a| json::string(a)))),
            ("served_by", json::string(served_by)),
        ])
    }

    /// A failed verdict's word on the declarations it was asked about:
    /// `` `list::List::len_twice` itself checked; the module's errors are in
    /// other declarations``, or each with how it fared. `None` where no
    /// declaration was named, or the target passed.
    pub(crate) fn decls_note(&self) -> Option<String> {
        if self.ok || self.decls.is_empty() {
            return None;
        }
        let name = |full: &str| format!("`{full}`");
        if self.decls.iter().all(|(_, s)| *s == "ok") {
            let names: Vec<String> = self.decls.iter().map(|(n, _)| name(n)).collect();
            let itself = if names.len() == 1 { "itself" } else { "themselves" };
            return Some(format!("{} {itself} checked; the module's errors are in other declarations", names.join(", ")));
        }
        let each: Vec<String> = self
            .decls
            .iter()
            .map(|(n, s)| {
                let how = match *s {
                    "ok" => "checked",
                    "failed" => "refused",
                    "not-found" => "not declared",
                    _ => "not checked",
                };
                format!("{} {how}", name(n))
            })
            .collect();
        Some(each.join(", "))
    }

    /// The human line: `path: ok (cache) — …`, or for a failed target the
    /// short renderer's `path: FAILED — 1 error`.
    fn human_line(&self, color: bool) -> String {
        match self.headline().split_once(' ') {
            Some((word, rest)) => format!("{}: {} {rest}{}", self.path, color::success(word, color), self.detail()),
            None if self.ok => format!("{}: {}{}", self.path, color::success("ok", color), self.detail()),
            None => format!("{}: FAILED", self.path),
        }
    }
}

/// The `HEATHER_*` variables set in this process that weaken a verdict or
/// select what a run means: what an `ok` cannot show by itself.
fn weakening_env() -> String {
    use heather_cli::args::Effect;
    json::array(
        heather_cli::args::spec::ENV
            .iter()
            .filter(|v| matches!(v.effect, Effect::Weakens | Effect::Selects))
            .filter_map(|v| {
                let value = std::env::var_os(v.name)?;
                Some(json::object(&[
                    ("name", json::string(v.name)),
                    ("value", json::string(&value.to_string_lossy())),
                ]))
            }),
    )
}

/// The `-Z` switches the run is under and where each came from
/// (docs/infrastructure/cli-design.md §5.2): `-Z` or its old variable.
fn z_json() -> String {
    json::array(heather_cli::switches::in_effect().into_iter().map(|z| {
        json::object(&[("name", json::string(z.name)), ("value", json::string(&z.value)), ("from", json::string(z.from))])
    }))
}

/// `-Z lexer=linked (from HEATHER_LEXER), -Z reads=check`, or `None`.
fn z_note() -> Option<String> {
    let z = heather_cli::switches::in_effect();
    if z.is_empty() {
        return None;
    }
    Some(z.iter().map(heather_cli::switches::InEffect::spelled).collect::<Vec<_>>().join(", "))
}

/// `line:col`, one-based, columns in characters.
fn line_col(src: &str, byte: usize) -> (usize, usize) {
    let mut at = byte.min(src.len());
    while !src.is_char_boundary(at) {
        at -= 1;
    }
    let upto = &src[..at];
    let line = upto.matches('\n').count() + 1;
    let start = upto.rfind('\n').map_or(0, |nl| nl + 1);
    (line, upto[start..].chars().count() + 1)
}

/// Receives a run's events and prints them in its format.
///
/// Every event is also written, as JSON, to the run's record when there is
/// one (`heather_cli::runs`), whatever the format and whatever
/// `--max-output` let through: the record is the unbounded copy that
/// `heather show` reads.
pub(crate) struct Reporter<'a> {
    format: Format,
    out: &'a mut dyn Write,
    err: &'a mut dyn Write,
    out_color: bool,
    err_color: bool,
    /// `process` or `daemon`: who answered, in the verdicts.
    served_by: &'static str,
    /// Diagnostics since the last verdict, and in the whole run.
    target: (usize, usize),
    total: (usize, usize),
    /// The run's record (`heather_cli::runs`).
    record: Option<heather_cli::runs::Record>,
    /// Diagnostics numbered in the order reported, from 1 (`d3`).
    seq: usize,
    /// `--max-output`: bytes of diagnostics left to print, and what was
    /// held back once they ran out (diagnostics, bytes).
    budget: Option<usize>,
    elided: (usize, usize),
    /// `heather goals`: the open goals in full, every other error on a
    /// line, no warnings; verdicts always.
    goals: bool,
    /// `--all-warnings`: print imported modules' warnings too. Without it
    /// they are recorded and counted (`hidden`, since the last verdict and
    /// in the whole run), not printed: a check of one file is about that
    /// file, as Cargo's is about the workspace and not its dependencies.
    all_warnings: bool,
    hidden: (usize, usize),
    /// Under `--max-output`, the short and JSON formats hold a target's
    /// diagnostics until its verdict and print its errors first, so the
    /// budget goes to what failed.
    pending: Vec<Pending>,
    /// Modules replayed from another build's image or moved from another
    /// dependency world: recorded one by one, said once at the end.
    stale: usize,
}

/// A diagnostic held for its target's verdict: its rank (errors first),
/// the bytes it counts against `--max-output`, and its text.
struct Pending {
    rank: u8,
    len: usize,
    text: String,
    to_err: bool,
}

impl<'a> Reporter<'a> {
    pub(crate) fn new(
        format: Format,
        out: &'a mut dyn Write,
        err: &'a mut dyn Write,
        (out_color, err_color): (bool, bool),
        served_by: &'static str,
    ) -> Self {
        // Colour is a terminal's; the other formats are read by programs.
        let human = format == Format::Human;
        Reporter {
            format,
            out,
            err,
            out_color: out_color && human,
            err_color: err_color && human,
            served_by,
            target: (0, 0),
            total: (0, 0),
            record: None,
            seq: 0,
            budget: None,
            elided: (0, 0),
            goals: false,
            all_warnings: false,
            hidden: (0, 0),
            pending: Vec::new(),
            stale: 0,
        }
    }

    /// `heather goals`'s listing (outside the JSON format, which is the
    /// same stream as `check`'s).
    pub(crate) fn with_goals(mut self, goals: bool) -> Self {
        self.goals = goals && self.format != Format::Json;
        self
    }

    /// Also writes every event to the run's record, which [`Self::end`]
    /// finishes.
    pub(crate) fn with_record(mut self, record: Option<heather_cli::runs::Record>) -> Self {
        self.record = record;
        self
    }

    /// `--max-output <bytes>`: how much of the diagnostics to print.
    pub(crate) fn with_max_output(mut self, bytes: Option<usize>) -> Self {
        self.budget = bytes;
        self
    }

    /// `--all-warnings`.
    pub(crate) fn with_all_warnings(mut self, all: bool) -> Self {
        self.all_warnings = all;
        self
    }

    /// Whether diagnostics wait for their target's verdict ([`Pending`]).
    fn holding(&self) -> bool {
        self.budget.is_some() && self.format != Format::Human
    }

    /// Prints a diagnostic's text, or holds it ([`Self::holding`]); says
    /// whether it was printed or held, rather than held back by
    /// `--max-output`.
    fn put(&mut self, rank: u8, len: usize, text: String, to_err: bool) -> bool {
        if self.holding() {
            self.pending.push(Pending { rank, len, text, to_err });
            return true;
        }
        if !self.fits(len) {
            return false;
        }
        let _ = if to_err { write!(self.err, "{text}") } else { write!(self.out, "{text}") };
        true
    }

    /// The held diagnostics, errors first and otherwise in the order they
    /// came, as far as `--max-output` lets them.
    fn release(&mut self) {
        let mut held = std::mem::take(&mut self.pending);
        held.sort_by_key(|p| p.rank);
        for p in held {
            if self.fits(p.len) {
                let _ = if p.to_err { write!(self.err, "{}", p.text) } else { write!(self.out, "{}", p.text) };
            }
        }
    }

    /// Whether events are wanted as JSON: for stdout or for the record.
    fn json_wanted(&self) -> bool {
        self.format == Format::Json || self.record.is_some()
    }

    /// One event: to the record, and to stdout in the JSON format when
    /// `print` (a diagnostic past `--max-output` is recorded only).
    fn emit(&mut self, fields: &[(&str, String)], print: bool) -> String {
        let mut all = vec![("v", json::number(EVENTS_VERSION))];
        all.extend(fields.iter().cloned());
        let line = json::object(&all);
        if let Some(record) = self.record.as_mut() {
            let _ = writeln!(record.events(), "{line}");
        }
        if print && self.format == Format::Json {
            let _ = writeln!(self.out, "{line}");
        }
        line
    }

    fn event(&mut self, fields: &[(&str, String)]) {
        self.emit(fields, true);
    }

    /// Whether a diagnostic of `len` printed bytes fits what `--max-output`
    /// has left; one that does not is counted as held back.
    fn fits(&mut self, len: usize) -> bool {
        let Some(left) = self.budget.as_mut() else { return true };
        if self.elided.0 == 0 && len <= *left {
            *left -= len;
            return true;
        }
        self.elided.0 += 1;
        self.elided.1 += len;
        false
    }

    /// A line the run says about itself: a cache file thrown away, a stale
    /// image replayed. Never a diagnostic.
    pub(crate) fn notice(&mut self, text: impl std::fmt::Display) {
        let text = text.to_string();
        if self.json_wanted() {
            self.event(&[("event", json::string("notice")), ("text", json::string(&text))]);
        }
        if self.format != Format::Json {
            let _ = writeln!(self.err, "{text}");
        }
    }

    /// A notice of the semantic cache. A module replayed from a stale image
    /// is the rule under `-P inner`, one per module, and the verdict already
    /// says the run accepted stale images: those are recorded and counted,
    /// and [`Self::end`] says how many in one line. Every other kind is a
    /// [`Self::notice`].
    pub(crate) fn cache_notice(&mut self, notice: &heather_cli::semantic::CacheNotice) {
        use heather_cli::semantic::CacheNoticeKind;
        if matches!(notice.kind, CacheNoticeKind::StaleReplayed | CacheNoticeKind::Relocated) {
            self.stale += 1;
            if self.record.is_some() {
                self.emit(
                    &[("event", json::string("notice")), ("text", json::string(&notice.to_string())), ("cache", json::string("stale"))],
                    false,
                );
            }
            return;
        }
        self.notice(notice);
    }

    /// One module's diagnostics, rendered against its own source and path:
    /// an error in an imported file is that file's error. `imported`: the
    /// module is not one of the targets, only loaded for them, so its
    /// warnings are not printed without `--all-warnings`. `expect_hint` is
    /// the number of `// expect-error` directives a run without
    /// `--expectations` did not read.
    pub(crate) fn module(
        &mut self,
        shown: &str,
        src: &str,
        errs: &[ElabError],
        warns: &[Warning],
        imported: bool,
        expect_hint: Option<usize>,
    ) {
        self.module_with_decl(shown, src, errs, warns, imported, expect_hint, None);
    }

    /// A single failed theorem can supply its already resolved name for
    /// JSON diagnostics and run history. Other errors use the file spans.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn module_with_decl(
        &mut self,
        shown: &str,
        src: &str,
        errs: &[ElabError],
        warns: &[Warning],
        imported: bool,
        expect_hint: Option<usize>,
        decl: Option<&str>,
    ) {
        let hide = imported && !self.all_warnings;
        let to_err = self.format == Format::Human && !self.goals;
        for w in warns {
            if hide {
                self.hidden.0 += 1;
                self.hidden.1 += 1;
            } else {
                self.target.1 += 1;
                self.total.1 += 1;
            }
            self.seq += 1;
            let id = format!("d{}", self.seq);
            let rendered = w.render_snippet(src, shown);
            let printed = match self.format {
                _ if self.goals || hide => String::new(),
                Format::Human => format!("{}\n", color::diagnostic(&rendered, color::Severity::Warning, self.err_color)),
                Format::Short => {
                    let (line, col) = line_col(src, w.span.start);
                    format!("{shown}:{line}:{col}: warning[{}]: {} ({id})\n", w.code(), capped(first_line(&w.msg)))
                }
                Format::Json => String::new(),
            };
            let line = self.json_wanted().then(|| {
                let mut fields = location(shown, src, w.span.start, w.span.end);
                if imported {
                    fields.push(("import", json::bool(true)));
                }
                self.diagnostic(&id, "warning", &w.code(), &w.msg, &capped(first_line(&w.msg)), &rendered, fields, 1, None)
            });
            if hide || self.goals {
                continue;
            }
            let (len, text) = match (self.format, line) {
                (Format::Json, Some(line)) => (rendered.len(), format!("{line}\n")),
                _ => (printed.len(), printed),
            };
            self.put(1, len, text, to_err);
        }
        if !warns.is_empty() && !hide && self.format == Format::Human && !self.goals {
            let count = plural(warns.len(), "warning", "warnings");
            let _ = writeln!(self.err, "{shown}: {}", color::warning_count(&count, self.err_color));
        }
        if errs.is_empty() {
            return;
        }
        // One source span elaborated for several declarations reports its
        // error once per declaration: a `section` head binder is spliced into
        // every member (docs/language/sections-design.md §5.3), a class
        // field's type into every projection. Identical renderings are shown
        // once, with their count.
        let mut distinct: Vec<(String, &ElabError, usize)> = Vec::new();
        for e in errs {
            let text = e.render_snippet(src, shown);
            match distinct.iter_mut().find(|(t, _, _)| *t == text) {
                Some((_, _, k)) => *k += 1,
                None => distinct.push((text, e, 1)),
            }
        }
        self.target.0 += distinct.len();
        self.total.0 += distinct.len();
        // The declarations the errors are inside, for `@failed`: a module's
        // top-level items, by span.
        let known = decl.filter(|_| errs.len() == 1);
        let items = if self.json_wanted() && known.is_none() { declarations(src) } else { Vec::new() };
        let module = module_name(shown);
        let mut first_shown = true;
        for (text, e, k) in &distinct {
            self.seq += 1;
            let id = format!("d{}", self.seq);
            let printed = match self.format {
                _ if self.goals => goals_text(e, src, shown, &id, self.format == Format::Short),
                Format::Human => {
                    let mut p = String::new();
                    if !first_shown {
                        p.push('\n');
                    }
                    p.push_str(&color::diagnostic(text, color::Severity::Error, self.err_color));
                    if *k > 1 {
                        p.push_str(&format!(
                            "  = this error was reported {k} times at this span, once per declaration elaborating it\n"
                        ));
                    }
                    p
                }
                Format::Short => {
                    let at = match e.span() {
                        Some(span) => {
                            let (line, col) = line_col(src, span.start);
                            format!("{shown}:{line}:{col}")
                        }
                        None => shown.to_string(),
                    };
                    let times = if *k > 1 { format!(" (reported {k} times)") } else { String::new() };
                    format!("{at}: error[{}]: {}{times} ({id})\n", e.code(), short_message(e))
                }
                Format::Json => String::new(),
            };
            let line = self.json_wanted().then(|| {
                let mut fields = match e.span() {
                    Some(span) => location(shown, src, span.start, span.end),
                    None => vec![("file", json::string(shown))],
                };
                let decl = known.or_else(|| {
                    let s = e.span()?;
                    items.iter().find(|(span, _)| span.start <= s.start && s.start < span.end)
                        .map(|(_, name)| name.as_str())
                });
                if let Some(name) = decl {
                    fields.push(("module", json::string(&module)));
                    fields.push(("decl", json::string(name)));
                }
                if imported {
                    fields.push(("import", json::bool(true)));
                }
                let goals = goals_json(e, src);
                let summary = short_message(e);
                self.diagnostic(&id, "error", &e.code(), e.to_string().trim_end(), &summary, text, fields, *k, goals)
            });
            let (len, out) = match (self.format, line) {
                (Format::Json, Some(line)) => (text.len(), format!("{line}\n")),
                _ => (printed.len(), printed),
            };
            if self.put(0, len, out, to_err) {
                first_shown = false;
            }
        }
        let hint = expect_hint.map(|n| {
            format!(
                "{shown}: {} here; `heather check --expectations` reads them",
                plural(n, "`// expect-error` directive", "`// expect-error` directives"),
            )
        });
        match self.format {
            _ if self.goals => {}
            Format::Human => {
                let count = plural(distinct.len(), "error", "errors");
                let _ = writeln!(self.err, "\n{shown}: {}", color::error_count(&count, self.err_color));
                if let Some(hint) = hint {
                    let _ = writeln!(self.err, "{hint}");
                }
            }
            Format::Short => {
                if let Some(hint) = hint {
                    let _ = writeln!(self.out, "{hint}");
                }
            }
            Format::Json => {
                if let Some(hint) = hint {
                    self.notice(&hint);
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn diagnostic(
        &mut self,
        id: &str,
        severity: &str,
        code: &str,
        message: &str,
        summary: &str,
        rendered: &str,
        location: Vec<(&str, String)>,
        repeats: usize,
        goals: Option<String>,
    ) -> String {
        let mut fields = vec![
            ("event", json::string("diagnostic")),
            ("id", json::string(id)),
            ("severity", json::string(severity)),
            ("code", json::string(code)),
            ("message", json::string(message)),
            // The message on one line, as the short format prints it.
            ("summary", json::string(summary)),
        ];
        fields.extend(location);
        fields.push(("repeats", json::number(repeats)));
        if let Some(goals) = goals {
            fields.push(("goals", goals));
        }
        fields.push(("rendered", json::string(rendered)));
        self.emit(&fields, false)
    }

    /// An error of the run rather than of a file's contents: an unreadable
    /// file, an `--only` name nothing declares, a forbidden axiom.
    pub(crate) fn error(&mut self, code: &str, message: &str) {
        self.target.0 += 1;
        self.total.0 += 1;
        self.seq += 1;
        let id = format!("d{}", self.seq);
        let line = format!("error[{code}]: {message}");
        self.release();
        if self.json_wanted() {
            let event = self.diagnostic(&id, "error", code, message, first_line(message), &format!("{line}\n"), Vec::new(), 1, None);
            if self.format == Format::Json {
                let _ = writeln!(self.out, "{event}");
            }
        }
        match self.format {
            Format::Human => {
                let _ = writeln!(self.err, "{}", color::cli_error(&line, self.err_color));
            }
            Format::Short => {
                let _ = writeln!(self.out, "{line}");
            }
            Format::Json => {}
        }
    }

    /// A target's verdict. The human format prints only a passing one, as
    /// it always has (a failing target's diagnostics and count are above
    /// it); the others print every one. Never held back by `--max-output`.
    pub(crate) fn verdict(&mut self, v: &Verdict) {
        self.release();
        let (errors, warnings) = std::mem::take(&mut self.target);
        let hidden = std::mem::take(&mut self.hidden.0);
        let line = v.json(errors, warnings, hidden, self.served_by);
        if let Some(record) = self.record.as_mut() {
            let _ = writeln!(record.events(), "{line}");
        }
        match self.format {
            Format::Human if !self.goals => {
                if v.ok {
                    let _ = writeln!(self.out, "{}", v.human_line(self.out_color));
                } else if let Some(note) = v.decls_note() {
                    let _ = writeln!(self.err, "{}: {note}", v.path);
                }
            }
            Format::Human | Format::Short => {
                let line = v.human_line(false);
                let _ = if v.ok {
                    writeln!(self.out, "{line}")
                } else {
                    let warned = match warnings {
                        0 => String::new(),
                        n => format!(", {}", plural(n, "warning", "warnings")),
                    };
                    let decls = v.decls_note().map_or_else(String::new, |note| format!("; {note}"));
                    writeln!(self.out, "{line} — {}{warned}{decls}", plural(errors, "error", "errors"))
                };
            }
            Format::Json => {
                let _ = writeln!(self.out, "{line}");
            }
        }
    }

    /// The end of the run, with its exit code.
    pub(crate) fn end(&mut self, exit: u8) {
        self.release();
        if self.stale > 0 {
            let text = format!(
                "cache: {} from images another build wrote or moved from another dependency world, each \
                 kernel-rechecked or vouched for by the verdict store; a run without stale images re-elaborates them \
                 (`heather show run:last#cache` lists them)",
                plural(self.stale, "module replayed", "modules replayed")
            );
            self.stale = 0;
            self.notice(text);
        }
        // A switch that selects what the run means is said beside its
        // verdicts, every time: on stderr, so the lines scripts read from
        // stdout keep their shape (JSON carries it in each verdict's `z`).
        if self.format != Format::Json
            && let Some(z) = z_note()
        {
            let _ = writeln!(self.err, "note: this run was under {z}");
        }
        let run = self.record.as_ref().map(|r| r.id.clone());
        // What `--max-output` held back, and where it is.
        if self.elided.0 > 0 {
            let (n, bytes) = self.elided;
            let fetch = match &run {
                Some(id) => format!("`heather show run:{id}` prints them"),
                None => "a run without `--max-output` prints them".to_string(),
            };
            let text = format!(
                "note: {} ({}) not shown under --max-output; {fetch}",
                plural(n, "more diagnostic", "more diagnostics"),
                size(bytes)
            );
            match self.format {
                Format::Human => {
                    let _ = writeln!(self.err, "{text}");
                }
                Format::Short => {
                    let _ = writeln!(self.out, "{text}");
                }
                Format::Json => {
                    let _ = writeln!(
                        self.out,
                        "{}",
                        json::object(&[
                            ("v", json::number(EVENTS_VERSION)),
                            ("event", json::string("elided")),
                            ("diagnostics", json::number(n)),
                            ("bytes", json::number(bytes)),
                            ("run", run.as_deref().map_or_else(json::null, json::string)),
                        ])
                    );
                }
            }
        }
        // Imported modules' warnings, in a person's output only: an agent
        // reads the count in the verdict, and pays for every line.
        if self.hidden.1 > 0 && self.format == Format::Human {
            let _ = writeln!(
                self.err,
                "note: {} in imported modules not shown; `--all-warnings` prints them",
                plural(self.hidden.1, "warning", "warnings")
            );
        }
        let (errors, warnings) = self.total;
        self.event(&[
            ("event", json::string("end")),
            ("status", json::string(if exit == 0 { "ok" } else { "failed" })),
            ("exit", json::number(exit as usize)),
            ("errors", json::number(errors)),
            ("warnings", json::number(warnings)),
            ("hidden_warnings", json::number(self.hidden.1)),
            ("served_by", json::string(self.served_by)),
            ("run", run.as_deref().map_or_else(json::null, json::string)),
        ]);
        let _ = self.out.flush();
        let _ = self.err.flush();
        if let Some(record) = self.record.as_mut() {
            record.finish(exit);
        }
    }
}

/// `heather goals`' text for one error: each open goal with its context
/// (or, `short`, on a line), and any other error on a line.
fn goals_text(e: &ElabError, src: &str, shown: &str, id: &str, short: bool) -> String {
    let ElabError::UnsolvedGoals { decl, goals } = e else {
        let at = match e.span() {
            Some(span) => {
                let (line, col) = line_col(src, span.start);
                format!("{shown}:{line}:{col}")
            }
            None => shown.to_string(),
        };
        return format!("{at}: error[{}]: {} ({id})\n", e.code(), short_message(e));
    };
    let mut out = String::new();
    for g in goals {
        let (line, col) = line_col(src, g.span.start);
        let name = match g.name.strip_prefix("#decreasing:") {
            Some(f) => format!("decreasing {f}"),
            None => format!("?{}", g.name),
        };
        if short {
            out.push_str(&format!("{shown}:{line}:{col}: {name} : {} (in {decl}; {id})\n", g.statement));
            continue;
        }
        out.push_str(&format!("{shown}:{line}:{col}: in `{decl}` ({id})\n"));
        out.push_str(&format!("  {name} : {}\n", g.statement));
        for (n, t) in &g.context {
            out.push_str(&format!("      {n} : {t}\n"));
        }
        if let Some(origin) = &g.origin {
            out.push_str(&format!("    = from {origin}\n"));
        }
        out.push('\n');
    }
    out
}

/// `12.3 KiB`, `512 B`.
fn size(bytes: usize) -> String {
    if bytes < 1024 { format!("{bytes} B") } else { format!("{:.1} KiB", bytes as f64 / 1024.0) }
}

/// A module's name as `--only` spells it: the file's stem.
fn module_name(shown: &str) -> String {
    std::path::Path::new(shown).file_stem().map_or_else(String::new, |s| s.to_string_lossy().into_owned())
}

/// The top-level declarations of `src` that `--only` can name, with their
/// spans. Nothing where the source does not parse.
fn declarations(src: &str) -> Vec<(heather_syntax::Span, String)> {
    let Ok(file) = heather_syntax::parse_file(src) else { return Vec::new() };
    file.items
        .iter()
        .filter_map(|item| match item {
            heather_syntax::ast::Item::Decl(d) => Some((item.span(), d.name.clone())),
            _ => None,
        })
        .collect()
}

/// An error in one line: its message's first, except that an unsolved-goal
/// listing names its goals (the listing's first line is only a heading).
fn short_message(e: &ElabError) -> String {
    match e {
        ElabError::UnsolvedGoals { decl, goals } => {
            let goals: Vec<String> = goals
                .iter()
                .map(|g| match g.name.strip_prefix("#decreasing:") {
                    Some(f) => format!("decreasing {f} : {}", g.statement),
                    None => format!("?{} : {}", g.name, g.statement),
                })
                .collect();
            capped(&format!("unsolved goals in `{decl}`: {}", goals.join("; ")))
        }
        // What the refusal means, without the kernel's name for it, which
        // the code already says (`conv/mismatch`) and the message keeps.
        ElabError::Kernel { decl, err, note, .. } => {
            let why = note.as_deref().unwrap_or_else(|| heather_elab::codes::kernel_phrase(*err));
            capped(&format!("the kernel rejected `{decl}`: {}", sentence(why)))
        }
        _ => capped(sentence(first_line(&e.to_string()))),
    }
}

/// The longest a summary runs: a line an agent reads in full, where
/// `heather show run:last#dN` has the rest.
const SUMMARY_MAX: usize = 200;

/// `text`'s first sentence: up to the first `. ` outside backticks (not
/// after `e.g.` or `i.e.`), without its full stop.
fn sentence(text: &str) -> &str {
    let mut quoted = false;
    let mut chars = text.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        match c {
            '`' => quoted = !quoted,
            '.' if !quoted && chars.peek().is_some_and(|(_, n)| *n == ' ') => {
                let head = &text[..i];
                if !(head.ends_with("e.g") || head.ends_with("i.e")) {
                    return head;
                }
            }
            _ => {}
        }
    }
    text.strip_suffix('.').unwrap_or(text)
}

/// `text`, cut at [`SUMMARY_MAX`] characters with an ellipsis.
fn capped(text: &str) -> String {
    match text.char_indices().nth(SUMMARY_MAX) {
        Some((at, _)) => format!("{}…", text[..at].trim_end()),
        None => text.to_string(),
    }
}

fn first_line(text: &str) -> &str {
    text.lines().next().unwrap_or("")
}

fn location<'k>(shown: &str, src: &str, start: usize, end: usize) -> Vec<(&'k str, String)> {
    let (line, col) = line_col(src, start);
    let (end_line, end_col) = line_col(src, end.max(start));
    vec![
        ("file", json::string(shown)),
        ("line", json::number(line)),
        ("col", json::number(col)),
        ("end_line", json::number(end_line)),
        ("end_col", json::number(end_col)),
        ("byte", json::array([json::number(start), json::number(end.max(start))])),
    ]
}

/// An unsolved-goal listing's goals, decoded: what an agent fills in next.
fn goals_json(e: &ElabError, src: &str) -> Option<String> {
    let ElabError::UnsolvedGoals { decl, goals } = e else {
        return None;
    };
    Some(json::array(goals.iter().map(|g| {
        let (line, col) = line_col(src, g.span.start);
        json::object(&[
            ("decl", json::string(decl)),
            ("name", json::string(&g.name)),
            ("statement", json::string(&g.statement)),
            (
                "context",
                json::array(g.context.iter().map(|(n, t)| {
                    json::object(&[("name", json::string(n)), ("type", json::string(t))])
                })),
            ),
            ("origin", g.origin.as_deref().map_or_else(json::null, json::string)),
            ("line", json::number(line)),
            ("col", json::number(col)),
        ])
    })))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn verdict(cache: Option<CacheCounts>) -> Verdict<'static> {
        Verdict {
            path: "f.hthr",
            ok: true,
            only: false,
            forced_items: 0,
            replayed_items: 1,
            expected_refusals: 0,
            cache,
            stale_images: false,
            decls: Vec::new(),
            axioms: Vec::new(),
        }
    }

    /// A failed module's verdict says how the declarations it was asked
    /// about fared on their own, and a passing one adds nothing.
    #[test]
    fn a_failed_verdict_names_its_declarations() {
        let mut v = verdict(None);
        v.only = true;
        v.decls = vec![("lists::List::len_twice".into(), "ok")];
        assert_eq!(v.decls_note(), None, "a passing verdict already says it");
        v.ok = false;
        assert_eq!(
            v.decls_note().as_deref(),
            Some("`lists::List::len_twice` itself checked; the module's errors are in other declarations")
        );
        v.decls.push(("lists::List::len_nil_append".into(), "failed"));
        v.decls.push(("lists::gone".into(), "not-found"));
        v.decls.push(("lists::later".into(), "not-checked"));
        assert_eq!(
            v.decls_note().as_deref(),
            Some(
                "`lists::List::len_twice` checked, `lists::List::len_nil_append` refused, `lists::gone` not declared, \
                 `lists::later` not checked"
            )
        );
        assert!(v.json(1, 0, 0, "process").contains(
            r#""decls":[{"name":"lists::List::len_twice","status":"ok"},{"name":"lists::List::len_nil_append","status":"failed"}"#
        ));
    }

    /// The `ok` lines are the record rendered, and read as they always have.
    #[test]
    fn the_ok_lines_keep_their_words() {
        assert_eq!(verdict(None).human_line(false), "f.hthr: ok");
        let mut v = verdict(None);
        v.axioms.push("example::assumption".into());
        assert_eq!(v.human_line(false), "f.hthr: ok — uses axiom: example::assumption");
        assert!(v.json(1, 0, 0, "process").contains(r#""axioms":["example::assumption"]"#));
        let mut v = verdict(None);
        v.expected_refusals = 2;
        assert_eq!(v.human_line(false), "f.hthr: ok — 2 expected refusals matched");
        let v = verdict(Some(CacheCounts {
            kernel_checked: 1,
            from_cache: 5,
            modules_replayed: 2,
            relocated: 0,
            vouched_whole: 1,
            resident: 0,
            deferred_tactic_modules: 0,
            stdlib_cache: false,
        }));
        assert_eq!(
            v.human_line(false),
            "f.hthr: ok (cache) — 1 declaration kernel-checked, 5 accepted from cache, \
             2 semantic modules replayed (1 vouched for whole), 1 declaration replayed after an edit"
        );
        let mut v = verdict(None);
        v.only = true;
        v.forced_items = 1;
        v.expected_refusals = 1;
        assert_eq!(
            v.human_line(false),
            "f.hthr: ok (only) — 1 declaration elaborated for --only, 1 replayed, 1 expected refusal matched"
        );
        v.ok = false;
        assert_eq!(v.human_line(false), "f.hthr: FAILED");
    }

    #[test]
    fn a_summary_is_the_first_sentence_and_at_most_a_line() {
        assert_eq!(
            sentence("cannot infer the type argument `A` of `List` here — no argument of `Nil` determines it. Two ways out: …"),
            "cannot infer the type argument `A` of `List` here — no argument of `Nil` determines it"
        );
        // Not at a full stop inside backticks, nor after `e.g.`.
        assert_eq!(sentence("write `a. b` instead. Then …"), "write `a. b` instead");
        assert_eq!(sentence("a binder, e.g. `x`, is unused"), "a binder, e.g. `x`, is unused");
        assert_eq!(sentence("one sentence."), "one sentence");
        let long = "x".repeat(SUMMARY_MAX + 50);
        let cut = capped(&long);
        assert_eq!(cut.chars().count(), SUMMARY_MAX + 1);
        assert!(cut.ends_with('…'));
        assert_eq!(capped("short"), "short");
    }

    #[test]
    fn positions_count_characters() {
        assert_eq!(line_col("ab\nδx", 5), (2, 2));
        assert_eq!(line_col("ab\nδx", 4), (2, 1), "inside a character: its start");
    }
}
