//! Small ANSI styling layer for the human-facing CLI.
//!
//! The elaborator deliberately returns plain diagnostic text: editors, tests,
//! and other callers should not have to remove terminal escapes. The binary
//! adds color at its final output boundary only when that stream is a terminal.

use std::io::IsTerminal;

#[derive(Clone, Copy)]
pub(crate) enum Severity {
    Error,
    Warning,
}

pub(crate) fn stderr_enabled() -> bool {
    std::io::stderr().is_terminal() && environment_allows_color()
}

pub(crate) fn stdout_enabled() -> bool {
    std::io::stdout().is_terminal() && environment_allows_color()
}

fn environment_allows_color() -> bool {
    std::env::var_os("NO_COLOR").is_none()
        && std::env::var_os("TERM").is_none_or(|term| term != "dumb")
}

pub(crate) fn diagnostic(text: &str, severity: Severity, enabled: bool) -> String {
    if !enabled {
        return text.to_string();
    }
    let severity_code = match severity {
        Severity::Error => "1;31",
        Severity::Warning => "1;33",
    };
    let label = match severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
    };
    let mut out = String::with_capacity(text.len() + 96);
    for (i, line) in text.split_inclusive('\n').enumerate() {
        if i == 0 && line.starts_with(label) {
            // The heading is `error[<code>]: …`: the code is part of it.
            let end = match line[label.len()..].strip_prefix('[') {
                Some(rest) => rest.find(']').map_or(label.len(), |close| label.len() + close + 2),
                None => label.len(),
            };
            out.push_str(&paint(&line[..end], severity_code));
            out.push_str(&line[end..]);
            continue;
        }
        if let Some(at) = line.find("-->") {
            out.push_str(&line[..at]);
            out.push_str(&paint(&line[at..].trim_end_matches('\n'), "36"));
            if line.ends_with('\n') {
                out.push('\n');
            }
            continue;
        }
        if let Some(bar) = line.find('|') {
            let after_bar = bar + 1;
            out.push_str(&paint(&line[..after_bar], "2;36"));
            let rest = &line[after_bar..];
            if let Some(caret) = rest.find('^') {
                out.push_str(&rest[..caret]);
                let end = rest[caret..]
                    .find(|c| c != '^')
                    .map_or(rest.len(), |n| caret + n);
                out.push_str(&paint(&rest[caret..end], severity_code));
                out.push_str(&rest[end..]);
            } else {
                out.push_str(rest);
            }
            continue;
        }
        out.push_str(line);
    }
    out
}

/// A refusal of the front door (`heather_cli::args::CliError::render`):
/// the coded `error[…]` heading in the error colour, each `= label:` bold.
pub(crate) fn cli_error(text: &str, enabled: bool) -> String {
    if !enabled {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len() + 64);
    for line in text.split_inclusive('\n') {
        if let Some(end) = line.starts_with("error[").then(|| line.find(']')).flatten() {
            out.push_str(&paint(&line[..=end], "1;31"));
            out.push_str(&line[end + 1..]);
        } else if let Some(rest) = line.strip_prefix("  = ")
            && let Some(colon) = rest.find(':')
            && !rest[..colon].contains(' ')
        {
            out.push_str("  ");
            out.push_str(&paint(&format!("= {}", &rest[..colon + 1]), "1;34"));
            out.push_str(&rest[colon + 1..]);
        } else {
            out.push_str(line);
        }
    }
    out
}

pub(crate) fn error_label(enabled: bool) -> String {
    styled("error", "1;31", enabled)
}

pub(crate) fn internal_error_label(enabled: bool) -> String {
    styled("internal error", "1;31", enabled)
}

pub(crate) fn warning_count(text: &str, enabled: bool) -> String {
    styled(text, "1;33", enabled)
}

pub(crate) fn error_count(text: &str, enabled: bool) -> String {
    styled(text, "1;31", enabled)
}

pub(crate) fn success(text: &str, enabled: bool) -> String {
    styled(text, "1;32", enabled)
}

pub(crate) fn bold(text: &str, enabled: bool) -> String {
    styled(text, "1", enabled)
}

pub(crate) fn dim(text: &str, enabled: bool) -> String {
    styled(text, "2", enabled)
}

pub(crate) fn cyan(text: &str, enabled: bool) -> String {
    styled(text, "36", enabled)
}

pub(crate) fn bold_cyan(text: &str, enabled: bool) -> String {
    styled(text, "1;36", enabled)
}

pub(crate) fn green(text: &str, enabled: bool) -> String {
    styled(text, "32", enabled)
}

pub(crate) fn bold_green(text: &str, enabled: bool) -> String {
    styled(text, "1;32", enabled)
}

pub(crate) fn yellow(text: &str, enabled: bool) -> String {
    styled(text, "33", enabled)
}

pub(crate) fn bold_yellow(text: &str, enabled: bool) -> String {
    styled(text, "1;33", enabled)
}

pub(crate) fn red(text: &str, enabled: bool) -> String {
    styled(text, "31", enabled)
}

pub(crate) fn bold_red(text: &str, enabled: bool) -> String {
    styled(text, "1;31", enabled)
}

pub(crate) fn magenta(text: &str, enabled: bool) -> String {
    styled(text, "35", enabled)
}

pub(crate) fn bold_magenta(text: &str, enabled: bool) -> String {
    styled(text, "1;35", enabled)
}

pub(crate) fn bold_blue(text: &str, enabled: bool) -> String {
    styled(text, "1;34", enabled)
}

/// Subtle light Unicode horizontal rule (`─`), dimmed when color is enabled.
pub(crate) fn rule(width: usize, enabled: bool) -> String {
    dim(&"─".repeat(width), enabled)
}

/// Subtle vertical gutter/divider (`│`), dimmed when color is enabled.
pub(crate) fn vsep(enabled: bool) -> String {
    dim("│", enabled)
}

/// Right-aligned signed integer delta cell padded BEFORE applying ANSI escapes.
/// When `lower_is_better` is true, negative deltas are bold green (wins) and
/// positive deltas are bold red (regressions); zero is dim.
pub(crate) fn signed_i64_cell(delta: i64, width: usize, lower_is_better: bool, enabled: bool) -> String {
    let raw = if delta > 0 { format!("+{delta}") } else { format!("{delta}") };
    let padded = format!("{raw:>width$}");
    if delta == 0 {
        dim(&padded, enabled)
    } else if (delta < 0) == lower_is_better {
        bold_green(&padded, enabled)
    } else {
        bold_red(&padded, enabled)
    }
}

/// Right-aligned fixed-point (`x100`) signed delta cell padded BEFORE ANSI escapes.
pub(crate) fn signed_x100_cell(delta: i64, width: usize, lower_is_better: bool, enabled: bool) -> String {
    let sign = if delta > 0 { "+" } else if delta < 0 { "-" } else { "" };
    let mag = delta.unsigned_abs();
    let raw = format!("{sign}{}.{:02}", mag / 100, mag % 100);
    let padded = format!("{raw:>width$}");
    if delta == 0 {
        dim(&padded, enabled)
    } else if (delta < 0) == lower_is_better {
        bold_green(&padded, enabled)
    } else {
        bold_red(&padded, enabled)
    }
}

/// Right-aligned relative percentage error cell (`+1.2%`, `-3.4%`, `0.0%`),
/// padded BEFORE ANSI escapes: `<5%` bold green, `5..15%` amber, `>=15%` bold red.
pub(crate) fn pct_err_cell(pred: f64, actual: f64, width: usize, enabled: bool) -> String {
    if actual <= 1e-6 {
        if pred <= 0.05 {
            return dim(&format!("{:>width$}", "0.0%"), enabled);
        }
        let raw = format!("+{pred:.2}");
        return yellow(&format!("{raw:>width$}"), enabled);
    }
    let p = (pred - actual) / actual * 100.0;
    let raw = format!("{p:+.1}%");
    let padded = format!("{raw:>width$}");
    let abs_p = p.abs();
    if abs_p < 5.0 {
        bold_green(&padded, enabled)
    } else if abs_p < 15.0 {
        yellow(&padded, enabled)
    } else {
        bold_red(&padded, enabled)
    }
}

/// Right-aligned `A/B` cycle ratio cell (`0.84x`, `1.25x`, `-`), padded BEFORE
/// ANSI escapes: `<=0.97x` bold green (A faster), `>=1.03x` bold red (A slower),
/// neutral band dim.
pub(crate) fn ratio_cell(a: f64, b: f64, width: usize, enabled: bool) -> String {
    if b <= 0.0 {
        return dim(&format!("{:>width$}", "-"), enabled);
    }
    let r = a / b;
    let raw = format!("{r:.2}x");
    let padded = format!("{raw:>width$}");
    if r <= 0.97 {
        bold_green(&padded, enabled)
    } else if r >= 1.03 {
        bold_red(&padded, enabled)
    } else {
        dim(&padded, enabled)
    }
}

pub(crate) fn styled(text: &str, code: &str, enabled: bool) -> String {
    if enabled { paint(text, code) } else { text.to_string() }
}

fn paint(text: &str, code: &str) -> String {
    format!("\x1b[{code}m{text}\x1b[0m")
}

#[cfg(test)]
pub(crate) fn strip_ansi(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c == '\x1b' {
            if chars.next() == Some('[') {
                for esc in chars.by_ref() {
                    if esc.is_ascii_alphabetic() {
                        break;
                    }
                }
            }
        } else {
            out.push(c);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{
        diagnostic, pct_err_cell, ratio_cell, signed_i64_cell, signed_x100_cell, strip_ansi,
        Severity,
    };

    const PLAIN: &str = "warning: something useful\n  --> f.hthr:2:5\n  |\n2 |     old\n  |     ^^^\n";

    #[test]
    fn disabled_color_is_byte_for_byte_plain() {
        assert_eq!(diagnostic(PLAIN, Severity::Warning, false), PLAIN);
    }

    #[test]
    fn warning_diagnostics_style_structure_but_not_source() {
        let styled = diagnostic(PLAIN, Severity::Warning, true);
        assert!(styled.starts_with("\x1b[1;33mwarning\x1b[0m: something useful"), "{styled:?}");
        assert!(styled.contains("\x1b[36m--> f.hthr:2:5\x1b[0m"), "{styled:?}");
        assert!(styled.contains("2 |\x1b[0m     old"), "{styled:?}");
        assert!(styled.contains("\x1b[1;33m^^^\x1b[0m"), "{styled:?}");
        assert!(styled.contains("    old"), "source text remains readable: {styled:?}");
    }

    #[test]
    fn errors_use_red() {
        let styled = diagnostic(&PLAIN.replacen("warning", "error", 1), Severity::Error, true);
        assert!(styled.starts_with("\x1b[1;31merror\x1b[0m"), "{styled:?}");
        assert!(styled.contains("\x1b[1;31m^^^\x1b[0m"), "{styled:?}");
    }

    #[test]
    fn padded_metric_cells_preserve_exact_width_and_plain_equivalence() {
        for d in [-12i64, 0, 7] {
            let plain = signed_i64_cell(d, 8, true, false);
            let ansi = signed_i64_cell(d, 8, true, true);
            assert_eq!(plain.len(), 8);
            assert!(!plain.contains('\x1b'));
            assert_eq!(strip_ansi(&ansi), plain);
        }
        assert!(signed_i64_cell(-10, 8, true, true).starts_with("\x1b[1;32m"));
        assert!(signed_i64_cell(5, 8, true, true).starts_with("\x1b[1;31m"));
        assert!(signed_i64_cell(0, 8, true, true).starts_with("\x1b[2m"));

        for d in [-425i64, 0, 150] {
            let plain = signed_x100_cell(d, 10, true, false);
            let ansi = signed_x100_cell(d, 10, true, true);
            assert_eq!(plain.len(), 10);
            assert_eq!(strip_ansi(&ansi), plain);
        }

        for (p, a) in [(10.1, 10.0), (11.0, 10.0), (13.0, 10.0), (0.0, 0.0)] {
            let plain = pct_err_cell(p, a, 9, false);
            let ansi = pct_err_cell(p, a, 9, true);
            assert_eq!(plain.len(), 9);
            assert_eq!(strip_ansi(&ansi), plain);
        }

        for (a, b) in [(8.0, 10.0), (10.0, 10.0), (13.0, 10.0), (10.0, 0.0)] {
            let plain = ratio_cell(a, b, 8, false);
            let ansi = ratio_cell(a, b, 8, true);
            assert_eq!(plain.len(), 8);
            assert_eq!(strip_ansi(&ansi), plain);
        }
    }
}
