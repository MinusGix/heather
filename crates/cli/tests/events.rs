//! The check event stream against its schema
//! (`docs/infrastructure/check-events.schema.json`): every line a run prints
//! with `--format json`, and every line its record keeps, is one of the
//! events the schema declares, with the fields it declares and no others.
//!
//! The runs cover each event and each optional field: errors inside a
//! declaration and outside any, warnings of the target and of an import,
//! open goals, a budget that holds diagnostics back, a cached run, scratch
//! source, and the record of each, as `show` replays it.
//!
//! The validator reads the keywords the schema uses and refuses any other,
//! so a keyword added to the schema is either checked here or the test says
//! it is not.

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

use serde_json::Value;

const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures");
const SCHEMA: &str = include_str!("../../../docs/infrastructure/check-events.schema.json");

fn workspace() -> PathBuf {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = std::env::temp_dir().join(format!("heather-events-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(dir.join(".heather")).unwrap();
    std::fs::write(dir.join(".heather/config.toml"), "[paths]\nsearch = [\".\"]\n\n[runs]\nkeep = 50\n").unwrap();
    for f in ["bad.hthr", "good.hthr", "warning.hthr"] {
        std::fs::copy(Path::new(FIXTURES).join(f), dir.join(f)).unwrap();
    }
    // A target whose only warning is its import's.
    std::fs::write(dir.join("uses_warning.hthr"), "import warning;\n\ntheorem t(): 1 = 1 { refl }\n").unwrap();
    dir
}

fn heather(dir: &Path, args: &[&str]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
    cmd.current_dir(dir).args(args);
    for var in ["HEATHER_RUNS", "HEATHER_LIMITS", "HEATHER_LIMITS_INHERITED", "HEATHER_FORMAT", "HEATHER_DAEMON_SOCKET"] {
        cmd.env_remove(var);
    }
    cmd.env("HEATHER_NO_DAEMON", "1");
    cmd.env("HOME", dir.join(".home"));
    cmd.stdin(Stdio::null()).output().expect("run heather")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// The schema keywords that say nothing to check.
const ANNOTATIONS: &[&str] = &["$schema", "$id", "title", "description", "$defs"];

struct Validator {
    root: Value,
}

impl Validator {
    fn resolve<'a>(&'a self, reference: &str) -> &'a Value {
        let name = reference.strip_prefix("#/$defs/").unwrap_or_else(|| panic!("unsupported $ref `{reference}`"));
        self.root["$defs"].get(name).unwrap_or_else(|| panic!("no $defs entry `{name}`"))
    }

    /// The reasons `value` does not meet `schema`, at `at`; none when it does.
    fn check(&self, schema: &Value, value: &Value, at: &str) -> Vec<String> {
        let Some(schema) = schema.as_object() else { panic!("a schema at {at} is not an object") };
        let mut wrong = Vec::new();
        for (keyword, arg) in schema {
            match keyword.as_str() {
                k if ANNOTATIONS.contains(&k) => {}
                "$ref" => wrong.extend(self.check(self.resolve(arg.as_str().unwrap()), value, at)),
                "oneOf" => {
                    let met = arg.as_array().unwrap().iter().filter(|s| self.check(s, value, at).is_empty()).count();
                    if met != 1 {
                        // The event's own kind says which branch was meant.
                        let meant = arg.as_array().unwrap().iter().find(|s| {
                            let s = match s.get("$ref") {
                                Some(r) => self.resolve(r.as_str().unwrap()),
                                None => s,
                            };
                            s.pointer("/properties/event/const").is_some_and(|c| Some(c) == value.get("event"))
                        });
                        match meant {
                            Some(s) => wrong.extend(self.check(s, value, at)),
                            None => wrong.push(format!("{at}: meets {met} of the `oneOf` branches, not one")),
                        }
                    }
                }
                "type" => {
                    let types: Vec<&str> = match arg {
                        Value::String(t) => vec![t.as_str()],
                        Value::Array(ts) => ts.iter().map(|t| t.as_str().unwrap()).collect(),
                        _ => panic!("`type` at {at}"),
                    };
                    let is = |t: &str| match t {
                        "object" => value.is_object(),
                        "array" => value.is_array(),
                        "string" => value.is_string(),
                        "integer" => value.is_u64() || value.is_i64(),
                        "number" => value.is_number(),
                        "boolean" => value.is_boolean(),
                        "null" => value.is_null(),
                        other => panic!("unknown type `{other}` at {at}"),
                    };
                    if !types.iter().any(|t| is(t)) {
                        wrong.push(format!("{at}: {value} is not of type {arg}"));
                    }
                }
                "const" => {
                    if value != arg {
                        wrong.push(format!("{at}: {value} is not {arg}"));
                    }
                }
                "enum" => {
                    if !arg.as_array().unwrap().contains(value) {
                        wrong.push(format!("{at}: {value} is not one of {arg}"));
                    }
                }
                "minimum" => {
                    if value.as_f64().is_some_and(|v| v < arg.as_f64().unwrap()) {
                        wrong.push(format!("{at}: {value} is below {arg}"));
                    }
                }
                "minItems" | "maxItems" => {
                    if let Some(items) = value.as_array() {
                        let n = arg.as_u64().unwrap() as usize;
                        if (keyword == "minItems" && items.len() < n) || (keyword == "maxItems" && items.len() > n) {
                            wrong.push(format!("{at}: {} items, against {keyword} {n}", items.len()));
                        }
                    }
                }
                "items" => {
                    if let Some(items) = value.as_array() {
                        for (i, item) in items.iter().enumerate() {
                            wrong.extend(self.check(arg, item, &format!("{at}[{i}]")));
                        }
                    }
                }
                "required" => {
                    if let Some(obj) = value.as_object() {
                        for name in arg.as_array().unwrap() {
                            if !obj.contains_key(name.as_str().unwrap()) {
                                wrong.push(format!("{at}: no field {name}"));
                            }
                        }
                    }
                }
                "properties" => {
                    if let Some(obj) = value.as_object() {
                        for (name, sub) in arg.as_object().unwrap() {
                            if let Some(field) = obj.get(name) {
                                wrong.extend(self.check(sub, field, &format!("{at}.{name}")));
                            }
                        }
                    }
                }
                "additionalProperties" => {
                    assert_eq!(arg, &Value::Bool(false), "only `additionalProperties: false` is read, at {at}");
                    if let Some(obj) = value.as_object() {
                        let declared = schema.get("properties").and_then(Value::as_object);
                        for name in obj.keys() {
                            if !declared.is_some_and(|d| d.contains_key(name)) {
                                wrong.push(format!("{at}: field `{name}` is not in the schema"));
                            }
                        }
                    }
                }
                other => panic!("the schema uses `{other}` at {at}, which this validator does not read"),
            }
        }
        wrong
    }
}

/// Every line of `stream` against the schema; the event kinds and the
/// optional fields seen are added to `seen`.
fn validate(v: &Validator, what: &str, stream: &str, seen: &mut std::collections::BTreeSet<String>) {
    for (i, line) in stream.lines().enumerate() {
        let value: Value = serde_json::from_str(line).unwrap_or_else(|e| panic!("{what}, line {}: not JSON ({e}): {line}", i + 1));
        let wrong = v.check(&v.root, &value, "event");
        assert!(wrong.is_empty(), "{what}, line {}: {line}\n{}", i + 1, wrong.join("\n"));
        let kind = value["event"].as_str().unwrap().to_string();
        for field in value.as_object().unwrap().keys() {
            seen.insert(format!("{kind}.{field}"));
        }
        seen.insert(kind);
    }
}

#[test]
fn every_event_meets_the_schema() {
    let v = Validator { root: serde_json::from_str(SCHEMA).expect("the schema is JSON") };
    let dir = workspace();
    let cache = dir.join("cache");
    let cache = cache.to_str().unwrap();
    let runs: &[(&[&str], Option<i32>)] = &[
        (&["check", "--format", "json", "bad.hthr"], Some(1)),
        (&["check", "--format", "json", "good.hthr", "warning.hthr"], Some(0)),
        (&["check", "--format", "json", "uses_warning.hthr"], Some(0)),
        (&["check", "--format", "json", "--all-warnings", "uses_warning.hthr"], Some(0)),
        (&["goals", "--format", "json", "bad.hthr"], Some(1)),
        (&["check", "--format", "json", "--max-output", "1", "bad.hthr"], Some(1)),
        // A declaration target in a module the store has not seen: checked
        // whole, with a notice that says so.
        (&["check", "--format", "json", "--cache", "--cache-dir", cache, "warning::apply"], Some(0)),
        (&["check", "--format", "json", "--cache", "--cache-dir", cache, "good.hthr"], Some(0)),
        (&["check", "--format", "json", "--cache", "--cache-dir", cache, "good.hthr"], Some(0)),
        (&["check", "--format", "json", "--cache", "--cache-dir", cache, "good::double"], Some(0)),
        (&["check", "--format", "json", "--only", "nothing", "--cache", "--cache-dir", cache, "good.hthr"], None),
        (&["check", "--format", "json", "-e", "theorem s(): 2 = 3 { refl }"], Some(1)),
    ];
    let mut seen = std::collections::BTreeSet::new();
    for (args, code) in runs {
        let out = heather(&dir, args);
        let what = format!("`heather {}`", args.join(" "));
        if let Some(code) = code {
            assert_eq!(out.status.code(), Some(*code), "{what}: {}{}", text(&out.stdout), text(&out.stderr));
        }
        let stdout = text(&out.stdout);
        assert!(!stdout.is_empty(), "{what} printed no events: {}", text(&out.stderr));
        validate(&v, &what, &stdout, &mut seen);
        // The record keeps every event, held back or not; `show` replays it.
        let shown = heather(&dir, &["show", "run:last", "--format", "json", "--all-warnings"]);
        validate(&v, &format!("the record of {what}"), &text(&shown.stdout), &mut seen);
    }
    for want in [
        "diagnostic.decl",
        "diagnostic.goals",
        "diagnostic.import",
        "diagnostic.byte",
        "elided",
        "notice",
        "verdict",
        "end",
    ] {
        assert!(seen.contains(want), "no run here showed `{want}`; seen: {seen:?}");
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// The schema itself: JSON, with a branch for every event kind the
/// reporter writes.
#[test]
fn the_schema_names_every_event() {
    let schema: Value = serde_json::from_str(SCHEMA).expect("the schema is JSON");
    let kinds: Vec<&str> =
        schema["$defs"].as_object().unwrap().values().filter_map(|d| d.pointer("/properties/event/const")?.as_str()).collect();
    for kind in ["diagnostic", "verdict", "notice", "elided", "end"] {
        assert!(kinds.contains(&kind), "{kind}");
    }
}

/// The validator refuses what the schema does not allow (a negative
/// control for the test above), and the rails' own events, which only a
/// stopped run prints (`tests/rails.rs` stops one), meet it.
#[test]
fn the_validator_refuses_and_the_rails_events_meet_the_schema() {
    let v = Validator { root: serde_json::from_str(SCHEMA).unwrap() };
    let refused = |line: &str| {
        let value: Value = serde_json::from_str(line).unwrap();
        let wrong = v.check(&v.root, &value, "event");
        assert!(!wrong.is_empty(), "accepted: {line}");
        wrong.join("\n")
    };
    let end = r#"{"v":1,"event":"end","status":"ok","exit":0,"errors":0,"warnings":0,"hidden_warnings":0,"served_by":"process","run":null}"#;
    let mut seen = std::collections::BTreeSet::new();
    validate(&v, "an end", end, &mut seen);
    assert!(refused(&end.replace(r#""run":null"#, r#""run":null,"extra":1"#)).contains("`extra` is not in the schema"));
    assert!(refused(&end.replace(r#","run":null"#, "")).contains("no field \"run\""));
    assert!(refused(&end.replace(r#""status":"ok""#, r#""status":"fine""#)).contains("is not one of"));
    assert!(refused(&end.replace(r#""exit":0"#, r#""exit":-1"#)).contains("below"));
    refused(r#"{"v":1,"event":"gossip"}"#);
    refused(r#"{"v":2,"event":"notice","text":"x"}"#);
    let rails = concat!(
        r#"{"v":1,"event":"diagnostic","id":"stop","severity":"error","code":"rail/cpu","message":"stopped at the CPU rail","#,
        r#""summary":"stopped at the CPU rail","repeats":1,"rendered":"error[rail/cpu]: stopped at the CPU rail\n"}"#,
        "\n",
        r#"{"v":1,"event":"end","status":"stopped","exit":3,"code":"rail/cpu","run":"r-7f3a1c"}"#,
        "\n",
        r#"{"v":1,"event":"end","status":"interrupted","exit":130,"code":"interrupted","run":null}"#,
    );
    validate(&v, "the rails' events", rails, &mut seen);
}
