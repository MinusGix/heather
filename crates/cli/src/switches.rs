//! `-Z <name>=<value>` and `--trace <a,b>` (docs/infrastructure/cli-design.md
//! §5.2).
//!
//! Both are names for variables the code below has always read
//! (`HEATHER_LEXER`, `HEATHER_READ_TRACE`, …): [`take`] removes the flags
//! from the command line and sets each one's variable in this process before
//! anything reads it, so nothing past `main` changes and the old variables
//! keep working as aliases. What this adds is the record: [`in_effect`]
//! names every semantics-selecting switch a run is under and where it came
//! from, `-Z` or the variable, and the assurance record prints it
//! (`-Z lexer=linked (from HEATHER_LEXER)`), so two transcripts with one
//! command line no longer hide two different runs.
//!
//! A `-Z` switch is declared `Daemon::Local`, and its variable is too, so a
//! run under one is never answered by a resident daemon reading its own
//! environment.

use std::sync::OnceLock;

use crate::args::CliError;
use crate::args::spec::{Switch, Trace, TraceValue, TRACES, Z_SWITCHES};

/// The `-Z` switches the command line set (by name), for [`in_effect`].
static FROM_FLAG: OnceLock<Vec<&'static str>> = OnceLock::new();

/// Where a switch in effect came from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InEffect {
    pub name: &'static str,
    pub value: String,
    /// `-Z`, or the variable's name.
    pub from: &'static str,
}

impl InEffect {
    /// `-Z lexer=linked`, with `(from HEATHER_LEXER)` when the variable set it.
    pub fn spelled(&self) -> String {
        if self.from == "-Z" {
            format!("-Z {}={}", self.name, self.value)
        } else {
            format!("-Z {}={} (from {})", self.name, self.value, self.from)
        }
    }
}

/// Reads one `-Z` value.
pub fn parse_z(spec: &str) -> Result<(&'static Switch, String), CliError> {
    let (name, value) = spec.split_once('=').unwrap_or((spec, ""));
    let Some(switch) = Z_SWITCHES.iter().find(|s| s.name == name) else {
        let mut err = CliError::new("cli/unknown-switch", format!("no `-Z {name}`"));
        if let Some(near) = crate::args::nearest(name, Z_SWITCHES.iter().map(|s| s.name)) {
            err.helps.push(format!("did you mean `-Z {near}`?"));
        }
        err.notes.push("`heather help -Z` lists the switches".into());
        return Err(err);
    };
    if !switch.values.contains(&value) {
        let mut err = CliError::new(
            "cli/unknown-switch",
            format!("`-Z {name}` is {}", switch.values.iter().map(|v| format!("`{name}={v}`")).collect::<Vec<_>>().join(", ")),
        );
        if value.is_empty() {
            err.message = format!("`-Z {name}` needs a value: {}", switch.values.join(", "));
        }
        return Err(err);
    }
    Ok((switch, value.to_string()))
}

/// Reads one `--trace` list (or `HEATHER_TRACE`): each item `name` or
/// `name=value`.
pub fn parse_traces(list: &str) -> Result<Vec<(&'static Trace, String)>, CliError> {
    let mut out = Vec::new();
    for item in list.split(',').map(str::trim).filter(|i| !i.is_empty()) {
        let (name, value) = match item.split_once('=') {
            Some((n, v)) => (n, Some(v)),
            None => (item, None),
        };
        let Some(trace) = TRACES.iter().find(|t| t.name == name) else {
            let mut err = CliError::new("cli/unknown-switch", format!("no trace `{name}`"));
            if let Some(near) = crate::args::nearest(name, TRACES.iter().map(|t| t.name)) {
                err.helps.push(format!("did you mean `--trace {near}`?"));
            }
            err.notes.push("`heather help --trace` lists the traces".into());
            return Err(err);
        };
        let value = match (trace.value, value) {
            (TraceValue::None, None) => "1".to_string(),
            (TraceValue::None, Some(v)) => {
                return Err(CliError::new("cli/unknown-switch", format!("trace `{name}` takes no value (`{name}={v}`)")));
            }
            (TraceValue::Optional(_), v) => v.unwrap_or("1").to_string(),
            (TraceValue::Required(what), None | Some("")) => {
                return Err(CliError::new("cli/unknown-switch", format!("trace `{name}` needs a value: `{name}={what}`")));
            }
            (TraceValue::Required(_), Some(v)) => v.to_string(),
        };
        out.push((trace, value));
    }
    Ok(out)
}

/// Takes every `-Z` and `--trace` out of `args` (canonical spelling, up to
/// a `--`), reads `HEATHER_TRACE`, and sets the variables they name. Call
/// once, first thing in `main`, while the process has one thread.
pub fn take(args: &mut Vec<String>) -> Result<(), CliError> {
    let mut z: Vec<(&'static Switch, String)> = Vec::new();
    let mut traces: Vec<(&'static Trace, String)> = Vec::new();
    if let Ok(list) = std::env::var("HEATHER_TRACE") {
        traces.extend(parse_traces(&list).map_err(|mut e| {
            e.message = format!("HEATHER_TRACE: {}", e.message);
            e
        })?);
    }
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--" => break,
            "--ignore-toolchain" => {
                args.remove(i);
            }
            "-Z" | "--trace" if i + 1 < args.len() => {
                let value = args.remove(i + 1);
                let flag = args.remove(i);
                if flag == "-Z" {
                    z.push(parse_z(&value)?);
                } else {
                    traces.extend(parse_traces(&value)?);
                }
            }
            _ => i += 1,
        }
    }
    for (trace, value) in &traces {
        set(trace.var, value);
    }
    for (switch, value) in &z {
        set(switch.var, value);
    }
    let _ = FROM_FLAG.set(z.iter().map(|(s, _)| s.name).collect());
    Ok(())
}

/// Sets a variable of this process.
///
/// `set_var` is `unsafe` because another thread may be reading the
/// environment; [`take`] runs as `main` starts, before the process has
/// another thread. One of the crate's two `#[allow(unsafe_code)]`s
/// (`limits.rs`' `lower` is the other).
#[allow(unsafe_code)]
fn set(var: &str, value: &str) {
    // SAFETY: called from `take` alone, at the start of `main`, while this
    // process has one thread (nothing has spawned one yet).
    unsafe { std::env::set_var(var, value) }
}

/// The semantics-selecting switches this run is under, and where each came
/// from: every `-Z` switch whose variable is set, whether by `-Z` or by
/// the environment.
pub fn in_effect() -> Vec<InEffect> {
    let flagged = FROM_FLAG.get().map(Vec::as_slice).unwrap_or(&[]);
    Z_SWITCHES
        .iter()
        .filter_map(|s| {
            // A value the switch does not know is not in effect: the code
            // that reads the variable ignores it (and says so).
            let value = std::env::var(s.var).ok().filter(|v| s.values.contains(&v.as_str()))?;
            let from = if flagged.contains(&s.name) { "-Z" } else { s.var };
            Some(InEffect { name: s.name, value, from })
        })
        .collect()
}

/// The traces this run prints: each name whose variable is set.
pub fn traces_in_effect() -> Vec<(&'static str, String)> {
    TRACES.iter().filter_map(|t| Some((t.name, std::env::var(t.var).ok().filter(|v| !v.is_empty())?))).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn z_names_a_switch_and_one_of_its_values() {
        let (s, v) = parse_z("lexer=linked").unwrap();
        assert_eq!((s.var, v.as_str()), ("HEATHER_LEXER", "linked"));
        assert_eq!(parse_z("kernel/self-checks=sampled").unwrap().0.var, "HEATHER_KERNEL_SELF_CHECKS");
        let typo = parse_z("lexr=linked").unwrap_err();
        assert_eq!(typo.code, "cli/unknown-switch");
        assert_eq!(typo.helps, vec!["did you mean `-Z lexer`?".to_string()]);
        assert!(parse_z("lexer=fast").unwrap_err().message.contains("`lexer=linked`"));
        assert!(parse_z("reads").unwrap_err().message.contains("needs a value"));
    }

    #[test]
    fn traces_read_names_and_values() {
        let t = parse_traces("read, sat=fit,conv/miss=list::len").unwrap();
        let got: Vec<(&str, &str)> = t.iter().map(|(t, v)| (t.var, v.as_str())).collect();
        assert_eq!(got, vec![("HEATHER_READ_TRACE", "1"), ("HEATHER_SAT_TRACE", "fit"), ("HEATHER_CONV_MISS_TRACE", "list::len")]);
        assert!(parse_traces("conv/miss").unwrap_err().message.contains("needs a value"));
        assert!(parse_traces("read=2").unwrap_err().message.contains("takes no value"));
        assert_eq!(parse_traces("optimise").unwrap_err().helps, vec!["did you mean `--trace optimize`?".to_string()]);
    }

    #[test]
    fn spelled_names_the_source() {
        let e = InEffect { name: "lexer", value: "linked".into(), from: "HEATHER_LEXER" };
        assert_eq!(e.spelled(), "-Z lexer=linked (from HEATHER_LEXER)");
        let e = InEffect { from: "-Z", ..e };
        assert_eq!(e.spelled(), "-Z lexer=linked");
    }
}
