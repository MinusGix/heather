//! `heather obj mine-rules` (`heather mine-rules-obj`):
//! Corpus-wide `--explain-optimizer=json` → `heather obj superopt` rule miner.
//!
//! Zero `unsafe` Rust and zero external JSON dependencies: ingests one or more
//! pre-generated `heather.perf.explain.v1` JSON files (single objects, arrays,
//! or NDJSON streams) and/or `.hthr` source files (running `native owned
//! --explain-optimizer=json` for discovered `owned fn`s), alpha-normalizes and
//! deduplicates `blocked_opportunities` across all routines, classifies every
//! blocker into three diagnostic buckets:
//!
//!   1. Missing algebraic/range rule (`missing_rule`) — feeds hot normalized
//!      expressions under `--budget` into `perf_superopt`'s abductive CEGIS
//!      engine, filters out rules already subsumed by `function_ir_rules.hthr`,
//!      and emits ready-to-paste zero-axiom `rule theorem` skeletons (with
//!      optional `--verify` kernel-checking).
//!   2. Missing loop-carried invariant (`missing_loop_invariant`) — pinpoints
//!      the loop parameter, bound, and back-edge idiom plus suggested
//!      `HeaderFact`.
//!   3. Missing caller precondition (`missing_precondition` / `Required`) —
//!      surfaces the routine-level contract needed in terms of source
//!      parameters from the function signature.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use crate::color;
use crate::perf_obj::CoreProfile;
use crate::perf_superopt::{
    self, BinOp, Expr, SuperoptCandidate, SuperoptResult, json_escape,
};

pub(crate) const MINE_RULES_SCHEMA: &str = "heather.perf.mine_rules.v1";

const USAGE: &str = "usage: heather obj mine-rules <input.json|input.hthr>... [--fn <name>]... [--budget <n>] [--max-len <1..=4>] [--width <8|16|32|64>] [--cpu <name>] [--rules <file.hthr>] [--verify] [--cache-dir <dir>] [--top <n>] [--json]";

// ===========================================================================
// 1. Minimal Safe Recursive-Descent JSON Parser

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum JsonVal {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    fn as_obj(&self) -> Option<&BTreeMap<String, JsonVal>> {
        match self {
            JsonVal::Obj(m) => Some(m),
            _ => None,
        }
    }

    fn as_arr(&self) -> Option<&[JsonVal]> {
        match self {
            JsonVal::Arr(v) => Some(v),
            _ => None,
        }
    }

    fn as_str(&self) -> Option<&str> {
        match self {
            JsonVal::Str(s) => Some(s),
            _ => None,
        }
    }

    fn as_f64(&self) -> Option<f64> {
        match self {
            JsonVal::Num(n) => Some(*n),
            _ => None,
        }
    }

    fn as_u64(&self) -> Option<u64> {
        self.as_f64().and_then(|n| {
            if n.is_finite() && n >= 0.0 { Some(n as u64) } else { None }
        })
    }

    fn as_usize(&self) -> Option<usize> {
        self.as_u64().map(|n| n as usize)
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(src: &'a str) -> Self {
        Self { bytes: src.as_bytes(), pos: 0 }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn expect(&mut self, b: u8) -> Result<(), String> {
        match self.peek() {
            Some(c) if c == b => {
                self.pos += 1;
                Ok(())
            }
            Some(c) => Err(format!("expected `{}` at byte {}, got `{}`", b as char, self.pos, c as char)),
            None => Err(format!("unexpected EOF at byte {}, expected `{}`", self.pos, b as char)),
        }
    }

    fn parse_value(&mut self) -> Result<JsonVal, String> {
        match self.peek() {
            Some(b'{') => self.parse_object(),
            Some(b'[') => self.parse_array(),
            Some(b'"') => self.parse_string().map(JsonVal::Str),
            Some(b't') => self.parse_lit(b"true", JsonVal::Bool(true)),
            Some(b'f') => self.parse_lit(b"false", JsonVal::Bool(false)),
            Some(b'n') => self.parse_lit(b"null", JsonVal::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            Some(c) => Err(format!("unexpected byte `{}` at offset {}", c as char, self.pos)),
            None => Err("unexpected EOF while parsing JSON".to_string()),
        }
    }

    fn parse_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        self.skip_ws();
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid JSON literal at byte {}", self.pos))
        }
    }

    fn parse_number(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        let start = self.pos;
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        if self.bytes.get(self.pos) == Some(&b'.') {
            self.pos += 1;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
        }
        if matches!(self.bytes.get(self.pos), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.bytes.get(self.pos), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| format!("non-UTF-8 number at byte {start}"))?;
        let n = s.parse::<f64>().map_err(|_| format!("invalid JSON number `{s}`"))?;
        Ok(JsonVal::Num(n))
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        if self.pos + 4 > self.bytes.len() {
            return Err(format!("truncated \\u escape at byte {}", self.pos));
        }
        let s = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
            .map_err(|_| "invalid UTF-8 in \\u escape".to_string())?;
        let v = u16::from_str_radix(s, 16).map_err(|_| format!("invalid hex escape `\\u{s}`"))?;
        self.pos += 4;
        Ok(v)
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect(b'"')?;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = *self
                    .bytes
                    .get(self.pos)
                    .ok_or_else(|| "unterminated escape in JSON string".to_string())?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000c}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code)
                            && self.bytes.get(self.pos..self.pos + 2) == Some(b"\\u")
                        {
                            self.pos += 2;
                            let low = self.parse_hex4()?;
                            if (0xDC00..=0xDFFF).contains(&low) {
                                let cp = 0x10000
                                    + (((code as u32 - 0xD800) << 10) | (low as u32 - 0xDC00));
                                if let Some(ch) = char::from_u32(cp) {
                                    out.push(ch);
                                    continue;
                                }
                            }
                            return Err("invalid UTF-16 surrogate pair in JSON string".to_string());
                        }
                        let ch = char::from_u32(code as u32)
                            .ok_or_else(|| format!("invalid Unicode scalar 0x{code:04x}"))?;
                        out.push(ch);
                    }
                    other => return Err(format!("unknown escape `\\{}` in JSON string", other as char)),
                }
            } else {
                // Advance one full UTF-8 character safely.
                let rest = std::str::from_utf8(&self.bytes[self.pos..])
                    .map_err(|_| format!("invalid UTF-8 in JSON string at byte {}", self.pos))?;
                let ch = rest.chars().next().unwrap();
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_array(&mut self) -> Result<JsonVal, String> {
        self.expect(b'[')?;
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_value()?);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                _ => return Err(format!("expected `,` or `]` in JSON array at byte {}", self.pos)),
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonVal, String> {
        self.expect(b'{')?;
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(map));
        }
        loop {
            let key = self.parse_string()?;
            self.expect(b':')?;
            let val = self.parse_value()?;
            map.insert(key, val);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(map));
                }
                _ => return Err(format!("expected `,` or `}}` in JSON object at byte {}", self.pos)),
            }
        }
    }
}

pub(crate) fn parse_json_values(src: &str) -> Result<Vec<JsonVal>, String> {
    let mut p = JsonParser::new(src);
    let mut vals = Vec::new();
    while p.peek().is_some() {
        vals.push(p.parse_value()?);
    }
    if vals.is_empty() {
        return Err("empty JSON input".to_string());
    }
    Ok(vals)
}

// ===========================================================================
// 2. Explain JSON Ingestion & `.hthr` Source Discovery

#[derive(Clone, Debug)]
pub(crate) struct ExplainBlocker {
    pub(crate) routine: usize,
    pub(crate) kind: String,
    pub(crate) loop_depth: usize,
    pub(crate) expr: String,
    pub(crate) blocked_rules: Vec<String>,
    pub(crate) known_facts: String,
    pub(crate) est_cyc_impact: f64,
}

#[derive(Clone, Debug)]
pub(crate) struct ExplainDoc {
    pub(crate) source: String,
    pub(crate) module: String,
    pub(crate) function: String,
    pub(crate) signature: String,
    pub(crate) blocked: Vec<ExplainBlocker>,
}

fn parse_explain_object(source: &str, val: &JsonVal) -> Result<ExplainDoc, String> {
    let obj = val.as_obj().ok_or_else(|| format!("{source}: expected JSON object"))?;
    let schema = obj
        .get("schema")
        .and_then(JsonVal::as_str)
        .ok_or_else(|| format!("{source}: missing `schema` field"))?;
    if schema != "heather.perf.explain.v1" {
        return Err(format!(
            "{source}: unsupported schema `{schema}` (expected `heather.perf.explain.v1`)"
        ));
    }
    let module = obj
        .get("module")
        .and_then(JsonVal::as_str)
        .unwrap_or("unknown")
        .to_string();
    let function = obj
        .get("function")
        .and_then(JsonVal::as_str)
        .unwrap_or("unknown")
        .to_string();
    let signature = obj
        .get("signature")
        .and_then(JsonVal::as_str)
        .unwrap_or("")
        .to_string();
    let optimizer = obj.get("optimizer").and_then(JsonVal::as_obj);

    let mut blocked = Vec::new();
    if let Some(arr) = optimizer
        .and_then(|o| o.get("blocked_opportunities"))
        .and_then(JsonVal::as_arr)
    {
        for item in arr {
            let Some(b) = item.as_obj() else { continue };
            let routine = b.get("routine").and_then(JsonVal::as_usize).unwrap_or(0);
            let kind = b
                .get("kind")
                .and_then(JsonVal::as_str)
                .unwrap_or("rule_miss")
                .to_string();
            let loop_depth = b.get("loop_depth").and_then(JsonVal::as_usize).unwrap_or(0);
            let expr = b
                .get("expr")
                .and_then(JsonVal::as_str)
                .unwrap_or("")
                .to_string();
            let blocked_rules: Vec<String> = b
                .get("blocked_rules")
                .and_then(JsonVal::as_arr)
                .map(|rs| rs.iter().filter_map(|v| v.as_str().map(String::from)).collect())
                .unwrap_or_default();
            let known_facts = b
                .get("known_facts")
                .and_then(JsonVal::as_str)
                .unwrap_or("")
                .to_string();
            let est_cyc_impact = b.get("est_cyc_impact").and_then(JsonVal::as_f64).unwrap_or(0.0);
            blocked.push(ExplainBlocker {
                routine,
                kind,
                loop_depth,
                expr,
                blocked_rules,
                known_facts,
                est_cyc_impact,
            });
        }
    }

    Ok(ExplainDoc {
        source: source.to_string(),
        module,
        function,
        signature,
        blocked,
    })
}

pub(crate) fn parse_explain_json_str(source: &str, text: &str) -> Result<Vec<ExplainDoc>, String> {
    let vals = parse_json_values(text).map_err(|e| format!("{source}: {e}"))?;
    let mut docs = Vec::new();
    for val in &vals {
        match val {
            JsonVal::Arr(arr) => {
                for item in arr {
                    docs.push(parse_explain_object(source, item)?);
                }
            }
            JsonVal::Obj(_) => docs.push(parse_explain_object(source, val)?),
            _ => return Err(format!("{source}: expected explain JSON object or array")),
        }
    }
    Ok(docs)
}

/// Discover `owned fn <name>(` declarations in a `.hthr` source file.
pub(crate) fn discover_owned_fns(source: &str) -> Vec<String> {
    let mut names = Vec::new();
    let mut seen = BTreeSet::new();
    for raw_line in source.lines() {
        let line = match raw_line.split_once("//") {
            Some((code, _)) => code,
            None => raw_line,
        }
        .trim();
        let rest = line
            .strip_prefix("pub ")
            .unwrap_or(line)
            .trim_start();
        if let Some(after) = rest.strip_prefix("owned fn ") {
            let ident: String = after
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if !ident.is_empty() && seen.insert(ident.clone()) {
                names.push(ident);
            }
        }
    }
    names
}

fn gather_from_hthr(
    path: &Path,
    fn_filters: &[String],
    cache_dir: Option<&str>,
) -> Result<Vec<ExplainDoc>, String> {
    let src = std::fs::read_to_string(path)
        .map_err(|e| format!("reading `{}`: {e}", path.display()))?;
    let discovered = discover_owned_fns(&src);
    let targets: Vec<String> = if fn_filters.is_empty() {
        discovered
    } else {
        discovered
            .into_iter()
            .filter(|name| fn_filters.iter().any(|f| f == name))
            .collect()
    };
    if targets.is_empty() {
        return Err(format!(
            "`{}`: no matching `owned fn` declarations found",
            path.display()
        ));
    }
    let exe = std::env::current_exe().map_err(|e| format!("finding current heather binary: {e}"))?;
    let mut docs = Vec::new();
    for func in &targets {
        let mut cmd = Command::new(&exe);
        cmd.arg("native")
            .arg("owned")
            .arg(path)
            .arg(func)
            .arg("--limits")
            .arg("dev")
            .arg("--cache")
            .arg("--no-certify")
            .arg("--no-daemon")
            .arg("--kernel-workers")
            .arg("1")
            .arg("--explain-optimizer=json");
        if let Some(dir) = cache_dir {
            cmd.arg("--cache-dir").arg(dir);
        }
        let out = cmd.output().map_err(|e| {
            format!("running `heather native owned {} {func}`: {e}", path.display())
        })?;
        if !out.status.success() {
            let stderr = String::from_utf8_lossy(&out.stderr);
            let msg = stderr.lines().take(4).collect::<Vec<_>>().join(" | ");
            return Err(format!(
                "`heather native owned {} {func}` failed: {msg}",
                path.display()
            ));
        }
        let stdout = String::from_utf8_lossy(&out.stdout);
        let label = format!("{}::{func}", path.display());
        docs.extend(parse_explain_json_str(&label, &stdout)?);
    }
    Ok(docs)
}

// ===========================================================================
// 3. Signature Parameter Mapping & Expression Alpha-Normalization

#[derive(Clone, Debug)]
struct SigParam {
    name: String,
    is_slice: bool,
    /// Word/ref SSA id assigned to this param's scalar value or slice length at L0.
    word_id: usize,
}

fn parse_signature_params(sig: &str) -> Vec<SigParam> {
    let Some(open) = sig.find('(') else { return Vec::new() };
    let Some(close) = sig[open + 1..].find(')') else { return Vec::new() };
    let inside = &sig[open + 1..open + 1 + close];
    if inside.trim().is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut next_id = 0usize;
    for part in inside.split(',') {
        let Some((name_raw, ty_raw)) = part.split_once(':') else { continue };
        let name = name_raw.trim().to_string();
        let ty = ty_raw.trim();
        let is_slice = ty.contains('[') || ty.starts_with("List<");
        if is_slice {
            // Lowering allocates (ref_id = next_id, len_word_id = next_id + 1).
            out.push(SigParam { name, is_slice: true, word_id: next_id + 1 });
            next_id += 2;
        } else {
            out.push(SigParam { name, is_slice: false, word_id: next_id });
            next_id += 1;
        }
    }
    out
}

fn describe_temp_from_sig(temp: &str, loop_depth: usize, params: &[SigParam]) -> Option<String> {
    let num: usize = temp.strip_prefix('t')?.parse().ok()?;
    if loop_depth == 0 {
        for p in params {
            if p.word_id == num {
                return Some(if p.is_slice {
                    format!("{}.len()", p.name)
                } else {
                    p.name.clone()
                });
            }
        }
    }
    None
}

#[derive(Clone, Debug)]
pub(crate) struct NormalizedExpr {
    pub(crate) raw_rhs: String,
    pub(crate) canonical: String,
    /// Ordered pairs `(original_temp, canonical_var)` (e.g. `("t60", "x")`).
    pub(crate) var_map: Vec<(String, String)>,
    pub(crate) normalized_known: String,
}

fn canonical_var_name(idx: usize) -> String {
    match idx {
        0 => "x".to_string(),
        1 => "y".to_string(),
        2 => "z".to_string(),
        3 => "w".to_string(),
        4 => "u".to_string(),
        5 => "v".to_string(),
        n => format!("v{n}"),
    }
}

pub(crate) fn split_assignment(expr: &str) -> (Option<String>, &str) {
    let trimmed = expr.trim();
    if let Some((lhs, rhs)) = trimmed.split_once(" = ") {
        let lhs_t = lhs.trim();
        if lhs_t.starts_with('t') && lhs_t[1..].chars().all(|c| c.is_ascii_digit()) && lhs_t.len() > 1 {
            return (Some(lhs_t.to_string()), rhs.trim());
        }
    }
    (None, trimmed)
}

fn rename_temps_in_text(text: &str, var_map: &mut Vec<(String, String)>, allow_insert: bool) -> String {
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b't' {
            let prev_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            if prev_ok {
                let mut j = i + 1;
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    j += 1;
                }
                let next_ok = j > i + 1
                    && (j == bytes.len() || !(bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_'));
                if next_ok {
                    let tok = &text[i..j];
                    if let Some((_, canon)) = var_map.iter().find(|(orig, _)| orig == tok) {
                        out.push_str(canon);
                    } else if allow_insert {
                        let canon = canonical_var_name(var_map.len());
                        var_map.push((tok.to_string(), canon.clone()));
                        out.push_str(&canon);
                    } else {
                        out.push_str(tok);
                    }
                    i = j;
                    continue;
                }
            }
        }
        // Advance one UTF-8 scalar cleanly.
        let ch = text[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

pub(crate) fn normalize_expr(raw_expr: &str, raw_known: &str) -> NormalizedExpr {
    let (_, rhs) = split_assignment(raw_expr);
    let mut var_map = Vec::new();
    let canonical_raw = rename_temps_in_text(rhs, &mut var_map, true);
    let canonical = canonical_raw.split_whitespace().collect::<Vec<_>>().join(" ");
    let normalized_known = if raw_known.trim().is_empty() {
        String::new()
    } else {
        rename_temps_in_text(raw_known.trim(), &mut var_map, false)
    };
    NormalizedExpr {
        raw_rhs: rhs.to_string(),
        canonical,
        var_map,
        normalized_known,
    }
}

// ===========================================================================
// 4. Three-Bucket Diagnostic Classifier

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Bucket {
    MissingRule,
    MissingLoopInvariant,
    MissingPrecondition,
}

impl Bucket {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Bucket::MissingRule => "missing_rule",
            Bucket::MissingLoopInvariant => "missing_loop_invariant",
            Bucket::MissingPrecondition => "missing_precondition",
        }
    }
}

#[derive(Clone, Debug)]
struct ClassifiedBlocker {
    bucket: Bucket,
    detail: String,
    /// Bucket 2: loop parameter & bound info.
    loop_param: Option<String>,
    bound_param: Option<String>,
    backedge_idiom: Option<String>,
    suggested_header_fact: Option<String>,
    /// Bucket 3: routine-level `Required` contract.
    required_contract: Option<String>,
}

fn is_bare_var_or_const(s: &str) -> bool {
    let t = s.trim();
    if t.is_empty() {
        return false;
    }
    t.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn split_top_level_cmp(expr: &str) -> Option<(&str, &'static str, &str)> {
    let bytes = expr.as_bytes();
    let mut depth = 0i32;
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b'=' if depth == 0 && bytes.get(i + 1) == Some(&b'=') => {
                return Some((expr[..i].trim(), "==", expr[i + 2..].trim()));
            }
            b'<' if depth == 0
                && bytes.get(i + 1) != Some(&b'<')
                && (i == 0 || bytes[i - 1] != b'<') =>
            {
                return Some((expr[..i].trim(), "<", expr[i + 1..].trim()));
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn sum_left_shifts(expr: &str) -> u32 {
    let mut total = 0u32;
    let mut rest = expr;
    while let Some(idx) = rest.find("<<") {
        let after = rest[idx + 2..].trim_start();
        let digits: String = after.chars().take_while(|c| c.is_ascii_digit()).collect();
        if let Ok(sh) = digits.parse::<u32>() {
            total = total.saturating_add(sh);
        }
        rest = &rest[idx + 2..];
    }
    total
}

fn is_pow2_check_pattern(canon: &str) -> bool {
    canon == "(x & (x - 1)) == 0" || canon == "((x & (x - 1)) == 0)"
}

fn has_algebraic_rewrite_shape(canon: &str) -> bool {
    if is_pow2_check_pattern(canon) {
        return false;
    }
    // Bitvector expressions with arithmetic/bitwise ops that aren't simple bare comparisons.
    let has_op = canon.contains("<<")
        || canon.contains(">>")
        || canon.contains('&')
        || canon.contains('|')
        || canon.contains('^')
        || canon.contains('*')
        || canon.contains(".resize(")
        || canon.contains(".ctz(");
    if !has_op {
        return false;
    }
    if let Some((lhs, op, rhs)) = split_top_level_cmp(canon) {
        // Comparisons like `(x & (y - 1)) < y` or `((x >> 3) << 3) == x` are algebraic/range rules
        // when the LHS is a compound bitvector expression (and not a multi-slice scaled bounds check).
        let _ = op;
        !is_bare_var_or_const(lhs) || !is_bare_var_or_const(rhs)
    } else {
        true
    }
}

fn is_cross_slice_scaled_check(norm: &NormalizedExpr, params: &[SigParam]) -> Option<(u64, String, String)> {
    let slice_params: Vec<&SigParam> = params.iter().filter(|p| p.is_slice).collect();
    if slice_params.len() < 2 {
        return None;
    }
    let (lhs, op, rhs) = split_top_level_cmp(&norm.canonical)?;
    if op != "<" || !is_bare_var_or_const(rhs) {
        return None;
    }
    let sh = sum_left_shifts(lhs);
    if sh == 0 || sh > 16 {
        return None;
    }
    // Cross-slice scaling: e.g. `(((x << 3) + (y.ctz(y) >> 3)) << 1) < z` or `((x << 1) + 1) < y`.
    let scale = 1u64 << sh;
    let src_slice = slice_params[0].name.clone();
    let dst_slice = slice_params[1].name.clone();
    Some((scale, src_slice, dst_slice))
}

fn substitute_sig_names(raw_rhs: &str, loop_depth: usize, params: &[SigParam]) -> String {
    let bytes = raw_rhs.as_bytes();
    let mut out = String::with_capacity(raw_rhs.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b't' {
            let prev_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            if prev_ok {
                let mut j = i + 1;
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    j += 1;
                }
                let next_ok = j > i + 1
                    && (j == bytes.len() || !(bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_'));
                if next_ok {
                    let tok = &raw_rhs[i..j];
                    if let Some(named) = describe_temp_from_sig(tok, loop_depth, params) {
                        out.push_str(&named);
                    } else {
                        out.push_str(tok);
                    }
                    i = j;
                    continue;
                }
            }
        }
        let ch = raw_rhs[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn infer_required_contract(
    blocker: &ExplainBlocker,
    norm: &NormalizedExpr,
    params: &[SigParam],
) -> String {
    if let Some((scale, s0, s1)) = is_cross_slice_scaled_check(norm, params) {
        return format!("Required: {scale} * {s0}.len() <= {s1}.len()");
    }
    let named_rhs = substitute_sig_names(&norm.raw_rhs, blocker.loop_depth, params);
    if is_pow2_check_pattern(&norm.canonical) {
        let var = norm
            .var_map
            .first()
            .and_then(|(t, _)| describe_temp_from_sig(t, blocker.loop_depth, params))
            .unwrap_or_else(|| {
                norm.var_map
                    .first()
                    .map(|(t, _)| t.clone())
                    .unwrap_or_else(|| "x".to_string())
            });
        return format!("Required: {var} > 0 && ({var} & ({var} - 1)) == 0");
    }
    if let Some((lhs, op, rhs)) = split_top_level_cmp(&named_rhs) {
        if op == "==" && rhs == "0" {
            return format!("Required: {lhs} > 0");
        }
        if op == "<" {
            if lhs.chars().all(|c| c.is_ascii_digit()) {
                return format!("Required: {rhs} <= {lhs}");
            }
            if rhs.ends_with(".len()") {
                return format!("Required: {lhs} < {rhs}");
            }
            if lhs.ends_with(".len()") {
                return format!("Required: {lhs} >= {rhs}");
            }
            return format!("Required: {lhs} < {rhs} (or !({lhs} < {rhs}))");
        }
        if op == "==" {
            return format!("Required: {lhs} != {rhs} (entry validation guard)");
        }
    }
    format!("Required: precondition discharging `{named_rhs}`")
}

fn classify_blocker(
    blocker: &ExplainBlocker,
    norm: &NormalizedExpr,
    params: &[SigParam],
) -> ClassifiedBlocker {
    let is_rule_miss = blocker.kind == "rule_miss";
    let only_below_rules = !blocker.blocked_rules.is_empty()
        && blocker
            .blocked_rules
            .iter()
            .all(|r| r == "below_yes" || r == "below_no");

    // 1. Multi-slice scaled bounds checks (e.g. `(((g << 3) + lane) << 1) < kv.len()`):
    //    When two slices lack a dominating length relation, this is a missing caller contract.
    if !is_rule_miss
        && let Some((scale, s0, s1)) = is_cross_slice_scaled_check(norm, params)
    {
        let req = format!("Required: {scale} * {s0}.len() <= {s1}.len()");
        return ClassifiedBlocker {
            bucket: Bucket::MissingPrecondition,
            detail: req.clone(),
            loop_param: None,
            bound_param: None,
            backedge_idiom: None,
            suggested_header_fact: None,
            required_contract: Some(req),
        };
    }

    // 2. Algebraic/range rule misses (within_shift, within_add, narrow_back, bitwise/arith rules, etc.):
    if is_rule_miss && !only_below_rules {
        let rules = blocker.blocked_rules.join(", ");
        let detail = if norm.normalized_known.is_empty() {
            format!("blocked rules [{rules}] on `{}`", norm.canonical)
        } else {
            format!("blocked rules [{rules}] (known: {})", norm.normalized_known)
        };
        return ClassifiedBlocker {
            bucket: Bucket::MissingRule,
            detail,
            loop_param: None,
            bound_param: None,
            backedge_idiom: None,
            suggested_header_fact: None,
            required_contract: None,
        };
    }

    // 3. Explicit algebraic/bitwise expressions that superopt can optimize or abduce a rule for
    //    (at L0 or L1 when not a bitmask wrap on a loop param and not a pow2 entry validation).
    if is_rule_miss && only_below_rules {
        if let Some((lhs, "<", rhs)) = split_top_level_cmp(&norm.canonical)
            && (!is_bare_var_or_const(lhs) || !is_bare_var_or_const(rhs))
        {
            return ClassifiedBlocker {
                bucket: Bucket::MissingRule,
                detail: format!("compound comparison `{}` blocked on below_yes/below_no", norm.canonical),
                loop_param: None,
                bound_param: None,
                backedge_idiom: None,
                suggested_header_fact: None,
                required_contract: None,
            };
        }
    }

    // 4. Loop-depth >= 1 blockers: classify into MissingLoopInvariant (or MissingRule for pure
    //    bitwise/SWAR identities like `((x & (~(x << 1))) & C) == 0`).
    if blocker.loop_depth >= 1 {
        // Distinguish algebraic bitwise masks (e.g. SWAR empty-byte test) vs loop parameter bounds.
        let is_swar_or_alg = norm.canonical.contains('^')
            || norm.canonical.contains('|')
            || (norm.canonical.contains('&') && !norm.canonical.contains("- 1"));
        if is_swar_or_alg && has_algebraic_rewrite_shape(&norm.canonical) {
            return ClassifiedBlocker {
                bucket: Bucket::MissingRule,
                detail: format!("hot loop [L{}] bitwise/algebraic predicate `{}`", blocker.loop_depth, norm.canonical),
                loop_param: None,
                bound_param: None,
                backedge_idiom: None,
                suggested_header_fact: None,
                required_contract: None,
            };
        }

        let (raw_lhs, cmp_op, raw_rhs) = split_top_level_cmp(&norm.raw_rhs)
            .unwrap_or((norm.raw_rhs.as_str(), "", ""));
        let first_temp = norm.var_map.first().map(|(t, _)| t.clone());
        let second_temp = norm.var_map.get(1).map(|(t, _)| t.clone());
        let (loop_param, bound_param, idiom, hfact) = if norm.canonical.contains('&')
            && norm.canonical.contains("- 1")
            && cmp_op == "<"
        {
            let bnd = raw_rhs.to_string();
            let lp = first_temp.clone().unwrap_or_else(|| "idx".to_string());
            (
                Some(lp.clone()),
                Some(bnd.clone()),
                "bitmask wrap `(& (bound - 1))` across back-edge".to_string(),
                format!("HRel(ScaleLe(1, {lp}, 1, {bnd})) + HRel(ScaleLe(0, {bnd}, 1, {bnd}))"),
            )
        } else if raw_lhs == "0" && cmp_op == "<" {
            let lp = raw_rhs.to_string();
            (
                Some(lp.clone()),
                None,
                "countdown / nonzero loop-header guard `0 < param`".to_string(),
                format!("HRel(ScaleLe(0, {lp}, 1, {lp})) or HRel(ScaleLe(1, {lp}, 0, bound))"),
            )
        } else if norm.canonical.contains("+ 1") && cmp_op == "<" {
            let lp = first_temp.clone().unwrap_or_else(|| "i".to_string());
            let bnd = raw_rhs.to_string();
            (
                Some(lp.clone()),
                Some(bnd.clone()),
                "monotone step `(param + 1) < bound` across back-edge".to_string(),
                format!("HRel(ScaleLe(1, {lp}, 1, {bnd}))"),
            )
        } else if cmp_op == "<" {
            let lp = first_temp.clone().unwrap_or_else(|| raw_lhs.to_string());
            let bnd = second_temp.clone().unwrap_or_else(|| raw_rhs.to_string());
            (
                Some(lp.clone()),
                Some(bnd.clone()),
                "relational upper bound `param < bound` across header/back-edge".to_string(),
                format!("HRel(ScaleLe(1, {lp}, 1, {bnd}))"),
            )
        } else if cmp_op == "==" && raw_rhs == "0" {
            let lp = first_temp.clone().unwrap_or_else(|| raw_lhs.to_string());
            (
                Some(lp.clone()),
                None,
                "loop-carried nonzero / tag-mask branch `param == 0`".to_string(),
                format!("HRel(ScaleLe(0, {lp}, 1, {lp})) (or genuine algorithmic exit)"),
            )
        } else {
            let lp = first_temp.clone();
            let bnd = second_temp.clone();
            let lp_s = lp.as_deref().unwrap_or("param");
            let bnd_s = bnd.as_deref().unwrap_or("other");
            (
                lp.clone(),
                bnd.clone(),
                format!("loop-carried comparison `{}`", norm.canonical),
                format!("HEqual({lp_s}, {bnd_s}) or HRel(...)"),
            )
        };
        let detail = format!("param {} via {idiom} -> {hfact}", loop_param.as_deref().unwrap_or("?"));
        return ClassifiedBlocker {
            bucket: Bucket::MissingLoopInvariant,
            detail,
            loop_param,
            bound_param,
            backedge_idiom: Some(idiom),
            suggested_header_fact: Some(hfact),
            required_contract: None,
        };
    }

    // 5. Loop-depth == 0: check for algebraic/bitwise rewrite candidate vs caller precondition.
    if has_algebraic_rewrite_shape(&norm.canonical)
        && !norm.raw_rhs.contains("< t")
        && !is_pow2_check_pattern(&norm.canonical)
    {
        return ClassifiedBlocker {
            bucket: Bucket::MissingRule,
            detail: format!("algebraic expression `{}` at L0", norm.canonical),
            loop_param: None,
            bound_param: None,
            backedge_idiom: None,
            suggested_header_fact: None,
            required_contract: None,
        };
    }

    let req = infer_required_contract(blocker, norm, params);
    ClassifiedBlocker {
        bucket: Bucket::MissingPrecondition,
        detail: req.clone(),
        loop_param: None,
        bound_param: None,
        backedge_idiom: None,
        suggested_header_fact: None,
        required_contract: Some(req),
    }
}

// ===========================================================================
// 5. Existing Rule Table Subsumption Filter (`function_ir_rules.hthr`)

#[derive(Clone, Debug, Default)]
pub(crate) struct ExistingRuleIndex {
    pub(crate) theorem_names: BTreeSet<String>,
}

impl ExistingRuleIndex {
    pub(crate) fn load(explicit: Option<&Path>) -> Self {
        let candidates: Vec<PathBuf> = if let Some(p) = explicit {
            vec![p.to_path_buf()]
        } else {
            let mut v = vec![PathBuf::from("lib/native/function_ir/function_ir_rules.hthr")];
            let manifest_rel = Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../lib/native/function_ir/function_ir_rules.hthr");
            v.push(manifest_rel);
            v
        };
        for path in candidates {
            if let Ok(text) = std::fs::read_to_string(&path) {
                return Self::parse_source(&text);
            }
        }
        Self::default()
    }

    pub(crate) fn parse_source(text: &str) -> Self {
        let mut theorem_names = BTreeSet::new();
        for raw_line in text.lines() {
            let line = raw_line.trim();
            let rest = line
                .strip_prefix("rule theorem ")
                .or_else(|| line.strip_prefix("theorem "));
            if let Some(after) = rest {
                let ident: String = after
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                if !ident.is_empty() {
                    theorem_names.insert(ident);
                }
            }
        }
        Self { theorem_names }
    }

    /// Check whether a synthesized `(target -> rewrite)` under optional precondition
    /// is already subsumed by an existing `rule theorem` in `function_ir_rules.hthr`.
    pub(crate) fn subsumed_by(
        &self,
        target: &Expr,
        cand: &SuperoptCandidate,
        blocked_rules: &[String],
    ) -> Option<String> {
        let has = |name: &str| self.theorem_names.contains(name);

        // 1. Exact structural matches against built-in `function_ir_rules.hthr` rules.
        match (target, &cand.expr) {
            (Expr::Bin(BinOp::Add, a, b), r)
                if (matches!(b.as_ref(), Expr::Const(0)) && a.as_ref() == r)
                    || (matches!(a.as_ref(), Expr::Const(0)) && b.as_ref() == r) =>
            {
                if has("add_zero") {
                    return Some("add_zero".to_string());
                }
            }
            (Expr::Bin(BinOp::Sub, a, b), r)
                if matches!(b.as_ref(), Expr::Const(0)) && a.as_ref() == r =>
            {
                if has("sub_zero") {
                    return Some("sub_zero".to_string());
                }
            }
            (Expr::Bin(BinOp::Sub, a, b), Expr::Const(0)) if a == b => {
                if has("sub_self") {
                    return Some("sub_self".to_string());
                }
            }
            (Expr::Bin(BinOp::And, a, b), Expr::Const(0))
                if matches!(a.as_ref(), Expr::Const(0)) || matches!(b.as_ref(), Expr::Const(0)) =>
            {
                if has("bitand_zero") {
                    return Some("bitand_zero".to_string());
                }
            }
            (Expr::Bin(BinOp::And, a, b), r) if a == b && a.as_ref() == r => {
                if has("bitand_self") {
                    return Some("bitand_self".to_string());
                }
            }
            (Expr::Bin(BinOp::Or, a, b), r)
                if (matches!(b.as_ref(), Expr::Const(0)) && a.as_ref() == r)
                    || (matches!(a.as_ref(), Expr::Const(0)) && b.as_ref() == r) =>
            {
                if has("bitor_zero") {
                    return Some("bitor_zero".to_string());
                }
            }
            (Expr::Bin(BinOp::Or, a, b), r) if a == b && a.as_ref() == r => {
                if has("bitor_self") {
                    return Some("bitor_self".to_string());
                }
            }
            (Expr::Bin(BinOp::Xor, a, b), r)
                if (matches!(b.as_ref(), Expr::Const(0)) && a.as_ref() == r)
                    || (matches!(a.as_ref(), Expr::Const(0)) && b.as_ref() == r) =>
            {
                if has("bitxor_zero") {
                    return Some("bitxor_zero".to_string());
                }
            }
            (Expr::Bin(BinOp::Xor, a, b), Expr::Const(0)) if a == b => {
                if has("bitxor_self") {
                    return Some("bitxor_self".to_string());
                }
            }
            (Expr::Shl(a, 0), r) if a.as_ref() == r => {
                if has("shl_zero") {
                    return Some("shl_zero".to_string());
                }
            }
            (Expr::Shr(a, 0), r) if a.as_ref() == r => {
                if has("shr_zero") {
                    return Some("shr_zero".to_string());
                }
            }
            // `(x & (y - 1)) < y -> 1` under `y != 0`: already covered by `below_and_sub_one` / `below_and_sub_one_left`!
            (Expr::Bin(BinOp::Lt, lhs, rhs), Expr::Const(1)) => {
                if let Expr::Bin(BinOp::And, _, mask) = lhs.as_ref()
                    && let Expr::Bin(BinOp::Sub, m_lhs, one) = mask.as_ref()
                    && matches!(one.as_ref(), Expr::Const(1))
                    && m_lhs == rhs
                    && has("below_and_sub_one")
                {
                    return Some("below_and_sub_one".to_string());
                }
                if let Expr::Bin(BinOp::And, mask, _) = lhs.as_ref()
                    && let Expr::Bin(BinOp::Sub, m_lhs, one) = mask.as_ref()
                    && matches!(one.as_ref(), Expr::Const(1))
                    && m_lhs == rhs
                    && has("below_and_sub_one_left")
                {
                    return Some("below_and_sub_one_left".to_string());
                }
            }
            // `(x + x) -> x << 1` or `x * 2 -> x << 1`
            (Expr::Bin(BinOp::Mul, a, b), Expr::Shl(r, k))
                if matches!(b.as_ref(), Expr::Const(c) if *c > 0 && c.is_power_of_two() && c.trailing_zeros() == u32::from(*k))
                    && a == r =>
            {
                if has("mul_pow2_shl") {
                    return Some("mul_pow2_shl".to_string());
                }
            }
            _ => {}
        }

        // 2. If `cand` only folds a comparison to constant 0/1 using a rule name already listed in
        //    `blocked_rules` AND present in `function_ir_rules.hthr` with NO new algebraic LHS.
        if matches!(cand.expr, Expr::Const(0 | 1)) && cand.precond.is_none() {
            for r in blocked_rules {
                if has(r) {
                    return Some(r.clone());
                }
            }
        }
        None
    }
}

// ===========================================================================
// 6. Aggregation, Deduplication, Superopt Synthesis & Skeleton Emission

#[derive(Clone, Debug)]
pub(crate) struct BlockerExample {
    pub(crate) routine_ref: String,
    pub(crate) loop_depth: usize,
    pub(crate) raw_expr: String,
    pub(crate) known_facts: String,
}

#[derive(Clone, Debug)]
pub(crate) struct MinedGroup {
    pub(crate) bucket: Bucket,
    pub(crate) canonical: String,
    pub(crate) occurrences: usize,
    pub(crate) total_est_cyc_impact: f64,
    pub(crate) max_loop_depth: usize,
    pub(crate) kinds: BTreeSet<String>,
    pub(crate) blocked_rules: BTreeSet<String>,
    pub(crate) routines: BTreeSet<String>,
    pub(crate) detail: String,
    pub(crate) loop_param: Option<String>,
    pub(crate) bound_param: Option<String>,
    pub(crate) backedge_idiom: Option<String>,
    pub(crate) suggested_header_fact: Option<String>,
    pub(crate) required_contract: Option<String>,
    pub(crate) examples: Vec<BlockerExample>,
}

#[derive(Clone, Debug)]
pub(crate) struct SynthesizedRule {
    pub(crate) rank: usize,
    pub(crate) name: String,
    pub(crate) target: String,
    pub(crate) rewrite: String,
    pub(crate) abduced_precond: Option<String>,
    pub(crate) coverage_pct: f64,
    pub(crate) latency_before: u64,
    pub(crate) latency_after: u64,
    pub(crate) uops_before: u64,
    pub(crate) uops_after: u64,
    pub(crate) est_cyc_impact: f64,
    pub(crate) occurrences: usize,
    pub(crate) routines: Vec<String>,
    pub(crate) subsumed_by: Option<String>,
    pub(crate) verified: Option<Result<(), String>>,
    pub(crate) rule_skeleton: String,
}

#[derive(Clone, Debug)]
pub(crate) struct MineConfig {
    pub(crate) budget: usize,
    pub(crate) max_len: usize,
    pub(crate) width: u8,
    pub(crate) verify: bool,
    pub(crate) cache_dir: Option<String>,
    pub(crate) profile: CoreProfile,
}

#[derive(Clone, Debug)]
pub(crate) struct MineReport {
    pub(crate) inputs: Vec<String>,
    pub(crate) functions_analyzed: usize,
    pub(crate) total_blockers: usize,
    pub(crate) unique_patterns: usize,
    pub(crate) existing_rules_loaded: usize,
    pub(crate) budget: usize,
    pub(crate) superopt_attempted: usize,
    pub(crate) subsumed_filtered: usize,
    pub(crate) missing_rules: Vec<MinedGroup>,
    pub(crate) missing_loop_invariants: Vec<MinedGroup>,
    pub(crate) missing_preconditions: Vec<MinedGroup>,
    pub(crate) synthesized_rules: Vec<SynthesizedRule>,
    pub(crate) subsumed_rules: Vec<SynthesizedRule>,
}

fn sanitize_rule_ident(idx: usize, target: &str) -> String {
    let mut slug = String::new();
    let mut prev_us = false;
    let chars: Vec<char> = target.chars().collect();
    let mut i = 0usize;
    while i < chars.len() {
        let two = if i + 1 < chars.len() { Some((chars[i], chars[i + 1])) } else { None };
        let (token, step) = match two {
            Some(('<', '<')) => ("shl", 2),
            Some(('>', '>')) => ("shr", 2),
            Some(('<', '=')) => ("le", 2),
            Some(('>', '=')) => ("ge", 2),
            Some(('=', '=')) => ("eq", 2),
            Some(('!', '=')) => ("ne", 2),
            _ => match chars[i] {
                '<' => ("lt", 1),
                '>' => ("gt", 1),
                '+' => ("add", 1),
                '-' => ("sub", 1),
                '*' => ("mul", 1),
                '&' => ("and", 1),
                '|' => ("or", 1),
                '^' => ("xor", 1),
                '~' => ("not", 1),
                '=' => ("eq", 1),
                c if c.is_ascii_alphanumeric() => {
                    slug.push(c.to_ascii_lowercase());
                    prev_us = false;
                    i += 1;
                    if slug.len() >= 28 {
                        break;
                    }
                    continue;
                }
                _ => ("_", 1),
            },
        };
        i += step;
        if token == "_" {
            if !prev_us && !slug.is_empty() {
                slug.push('_');
                prev_us = true;
            }
        } else {
            if !prev_us && !slug.is_empty() {
                slug.push('_');
            }
            slug.push_str(token);
            slug.push('_');
            prev_us = true;
        }
        if slug.len() >= 28 {
            break;
        }
    }
    let trimmed = slug.trim_matches('_');
    if trimmed.is_empty() {
        format!("mined_rule_{idx}")
    } else {
        format!("mined_rule_{idx}_{trimmed}")
    }
}

fn emit_rule_theorem_skeleton(
    name: &str,
    target: &Expr,
    cand: &SuperoptCandidate,
    width: u8,
    routines: &[String],
) -> String {
    let mut var_set = BTreeSet::new();
    target.collect_vars(&mut var_set);
    if var_set.is_empty() {
        var_set.insert(0);
    }
    let vars_decl: String = var_set
        .iter()
        .map(|&i| match i {
            0 => "x",
            1 => "y",
            _ => "z",
        })
        .collect::<Vec<_>>()
        .join(", ");
    let ty = match width {
        8 => "u8",
        16 => "u16",
        32 => "u32",
        _ => "u64",
    };
    let lhs = target.fmt_heather(width);
    let rhs = if target.is_bool() {
        match cand.expr {
            Expr::Const(0) => "False".to_string(),
            Expr::Const(1) => "True".to_string(),
            _ => cand.expr.fmt_heather(width),
        }
    } else {
        cand.expr.fmt_heather(width)
    };
    let mut out = String::new();
    let _ = writeln!(out, "// Mined from: {}", routines.join(", "));
    let _ = writeln!(
        out,
        "// Rewrite:    {}  ==>  {}",
        target.fmt_readable(width),
        cand.expr.fmt_readable(width)
    );
    if let Some(ref pre) = cand.precond {
        let _ = writeln!(
            out,
            "// Precond:    {} ({:.1}% domain coverage)",
            pre.label, cand.coverage_pct
        );
        let _ = writeln!(
            out,
            "rule theorem {name}({vars_decl}: {ty}, h: {}): {lhs} = {rhs} {{ by bv_decide() }}",
            pre.heather_prop
        );
    } else {
        let _ = writeln!(
            out,
            "rule theorem {name}({vars_decl}: {ty}): {lhs} = {rhs} {{ by bv_decide() }}"
        );
    }
    out
}

fn verify_superopt_result(
    res: &SuperoptResult,
    cache_dir: Option<&str>,
) -> Result<(), String> {
    let Some(ref src) = res.theorem_source else {
        return Err("no theorem source emitted".to_string());
    };
    let tmp = std::env::temp_dir().join(format!(
        "heather_mine_rules_{}_{}.hthr",
        std::process::id(),
        res.candidates_explored
    ));
    std::fs::write(&tmp, src).map_err(|e| format!("writing temp theorem: {e}"))?;
    let outcome = perf_superopt::verify_theorem_file(&tmp, cache_dir);
    let _ = std::fs::remove_file(&tmp);
    outcome
}

fn sort_groups(groups: &mut [MinedGroup]) {
    groups.sort_by(|a, b| {
        b.total_est_cyc_impact
            .total_cmp(&a.total_est_cyc_impact)
            .then_with(|| b.max_loop_depth.cmp(&a.max_loop_depth))
            .then_with(|| b.occurrences.cmp(&a.occurrences))
            .then_with(|| a.canonical.cmp(&b.canonical))
    });
}

pub(crate) fn mine_corpus(
    docs: &[ExplainDoc],
    existing: &ExistingRuleIndex,
    cfg: &MineConfig,
) -> MineReport {
    let mut grouped: BTreeMap<(Bucket, String), MinedGroup> = BTreeMap::new();
    let mut inputs = Vec::new();
    let mut seen_inputs = BTreeSet::new();
    let mut total_blockers = 0usize;

    for doc in docs {
        if seen_inputs.insert(doc.source.clone()) {
            inputs.push(doc.source.clone());
        }
        let params = parse_signature_params(&doc.signature);
        for b in &doc.blocked {
            total_blockers += 1;
            let norm = normalize_expr(&b.expr, &b.known_facts);
            let cls = classify_blocker(b, &norm, &params);
            let routine_ref = format!("{}::{}[r{}]", doc.module, doc.function, b.routine);

            // For Bucket 3, key by the normalized Required contract so identical
            // contracts across routines deduplicate cleanly.
            let key_pat = match cls.bucket {
                Bucket::MissingPrecondition => cls
                    .required_contract
                    .clone()
                    .unwrap_or_else(|| norm.canonical.clone()),
                _ => norm.canonical.clone(),
            };

            let entry = grouped
                .entry((cls.bucket, key_pat.clone()))
                .or_insert_with(|| MinedGroup {
                    bucket: cls.bucket,
                    canonical: norm.canonical.clone(),
                    occurrences: 0,
                    total_est_cyc_impact: 0.0,
                    max_loop_depth: 0,
                    kinds: BTreeSet::new(),
                    blocked_rules: BTreeSet::new(),
                    routines: BTreeSet::new(),
                    detail: cls.detail.clone(),
                    loop_param: cls.loop_param.clone(),
                    bound_param: cls.bound_param.clone(),
                    backedge_idiom: cls.backedge_idiom.clone(),
                    suggested_header_fact: cls.suggested_header_fact.clone(),
                    required_contract: cls.required_contract.clone(),
                    examples: Vec::new(),
                });
            entry.occurrences += 1;
            entry.total_est_cyc_impact += b.est_cyc_impact;
            entry.max_loop_depth = entry.max_loop_depth.max(b.loop_depth);
            entry.kinds.insert(b.kind.clone());
            for r in &b.blocked_rules {
                entry.blocked_rules.insert(r.clone());
            }
            entry.routines.insert(routine_ref.clone());
            if entry.examples.len() < 3 {
                entry.examples.push(BlockerExample {
                    routine_ref,
                    loop_depth: b.loop_depth,
                    raw_expr: b.expr.clone(),
                    known_facts: b.known_facts.clone(),
                });
            }
        }
    }

    let mut missing_rules = Vec::new();
    let mut missing_loop_invariants = Vec::new();
    let mut missing_preconditions = Vec::new();
    for group in grouped.into_values() {
        match group.bucket {
            Bucket::MissingRule => missing_rules.push(group),
            Bucket::MissingLoopInvariant => missing_loop_invariants.push(group),
            Bucket::MissingPrecondition => missing_preconditions.push(group),
        }
    }
    sort_groups(&mut missing_rules);
    sort_groups(&mut missing_loop_invariants);
    sort_groups(&mut missing_preconditions);

    let unique_patterns =
        missing_rules.len() + missing_loop_invariants.len() + missing_preconditions.len();

    // Feed top hot Bucket-1 candidates into `perf_superopt` up to `cfg.budget`.
    let mut superopt_attempted = 0usize;
    let mut synthesized_rules = Vec::new();
    let mut subsumed_rules = Vec::new();
    let mut next_rank = 1usize;

    for group in &missing_rules {
        if superopt_attempted >= cfg.budget {
            break;
        }
        let Ok(expr) = perf_superopt::parse_expr(&group.canonical) else {
            continue;
        };
        superopt_attempted += 1;
        // For value-producing expressions, prefer unconditional 100%-coverage
        // rewrites before abducing preconditions; for boolean comparisons,
        // abduce preconditions directly so branch-eliminating collapses (`0`/`1`)
        // are found and checked against existing range/order rules.
        let is_bool_target = matches!(&expr, Expr::Bin(BinOp::Lt | BinOp::Eq, _, _));
        let mut res = perf_superopt::superoptimize(
            &expr,
            cfg.width,
            cfg.max_len,
            is_bool_target,
            &cfg.profile,
        );
        if !is_bool_target && res.best.is_none() {
            res = perf_superopt::superoptimize(
                &expr,
                cfg.width,
                cfg.max_len,
                true,
                &cfg.profile,
            );
        }
        let Some(ref cand) = res.best else { continue };
        let blocked_vec: Vec<String> = group.blocked_rules.iter().cloned().collect();
        let subsumed_by = existing.subsumed_by(&expr, cand, &blocked_vec);
        let routines: Vec<String> = group.routines.iter().cloned().collect();
        let name = sanitize_rule_ident(next_rank, &group.canonical);
        let rule_skeleton = emit_rule_theorem_skeleton(&name, &expr, cand, cfg.width, &routines);

        let verified = if subsumed_by.is_none() && cfg.verify {
            Some(verify_superopt_result(&res, cfg.cache_dir.as_deref()))
        } else {
            None
        };

        let synth = SynthesizedRule {
            rank: next_rank,
            name,
            target: expr.fmt_readable(cfg.width),
            rewrite: cand.expr.fmt_readable(cfg.width),
            abduced_precond: cand.precond.as_ref().map(|p| p.label.clone()),
            coverage_pct: cand.coverage_pct,
            latency_before: res.target_cost.latency_cyc,
            latency_after: cand.cost.latency_cyc,
            uops_before: res.target_cost.uops,
            uops_after: cand.cost.uops,
            est_cyc_impact: group.total_est_cyc_impact,
            occurrences: group.occurrences,
            routines,
            subsumed_by: subsumed_by.clone(),
            verified,
            rule_skeleton,
        };
        if subsumed_by.is_some() {
            subsumed_rules.push(synth);
        } else {
            next_rank += 1;
            synthesized_rules.push(synth);
        }
    }

    MineReport {
        inputs,
        functions_analyzed: docs.len(),
        total_blockers,
        unique_patterns,
        existing_rules_loaded: existing.theorem_names.len(),
        budget: cfg.budget,
        superopt_attempted,
        subsumed_filtered: subsumed_rules.len(),
        missing_rules,
        missing_loop_invariants,
        missing_preconditions,
        synthesized_rules,
        subsumed_rules,
    }
}

// ===========================================================================
// 7. Terminal & JSON Presentation

fn truncate_str(s: &str, max: usize) -> String {
    if s.chars().count() <= max {
        s.to_string()
    } else {
        let mut out: String = s.chars().take(max.saturating_sub(1)).collect();
        out.push('…');
        out
    }
}

pub(crate) fn render_terminal(
    report: &MineReport,
    profile: &CoreProfile,
    top: usize,
    use_color: bool,
) -> String {
    let mut out = String::new();
    let hrule = color::rule(88, use_color);
    let gutter = color::vsep(use_color);

    let _ = writeln!(
        out,
        "{}  {}",
        color::bold("mine-rules", use_color),
        color::dim(
            &format!(
                "[funcs={}, blockers={}, unique={}, cpu={}, budget={}, superopt={}, existing_rules={}]",
                report.functions_analyzed,
                report.total_blockers,
                report.unique_patterns,
                profile.name,
                report.budget,
                report.superopt_attempted,
                report.existing_rules_loaded,
            ),
            use_color,
        ),
    );
    let _ = writeln!(out, "{hrule}");
    let _ = writeln!(
        out,
        "  {} {}   {} {}   {} {}   {} {}   {} {}",
        color::bold_yellow("missing_rule:", use_color),
        report.missing_rules.len(),
        color::bold_cyan("missing_loop_invariant:", use_color),
        report.missing_loop_invariants.len(),
        color::bold_magenta("missing_precondition:", use_color),
        report.missing_preconditions.len(),
        color::bold_green("synthesized:", use_color),
        report.synthesized_rules.len(),
        color::dim("subsumed_filtered:", use_color),
        report.subsumed_filtered,
    );

    // Bucket 1: Missing algebraic/range rules
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "{} {}",
        color::bold_yellow("1. Missing algebraic/range rule", use_color),
        color::dim(&format!("({} unique pattern(s))", report.missing_rules.len()), use_color),
    );
    if report.missing_rules.is_empty() {
        let _ = writeln!(out, "  {gutter} {}", color::dim("none", use_color));
    } else {
        let hdr = format!(
            "{:>4} {:>8} {:>4} {:>4}  {:<36}  {}",
            "rank", "impact", "hits", "loop", "canonical pattern", "diagnosis / blocked rules"
        );
        let _ = writeln!(out, "  {gutter} {}", color::dim(&hdr, use_color));
        for (i, g) in report.missing_rules.iter().take(top).enumerate() {
            let depth = format!("L{}", g.max_loop_depth);
            let depth_s = if g.max_loop_depth > 0 {
                color::yellow(&format!("{depth:>4}"), use_color)
            } else {
                color::dim(&format!("{depth:>4}"), use_color)
            };
            let pat = truncate_str(&g.canonical, 36);
            let _ = writeln!(
                out,
                "  {gutter} {:>4} {:>7.1}c {:>4} {}  {:<36}  {}",
                i + 1,
                g.total_est_cyc_impact,
                g.occurrences,
                depth_s,
                pat,
                g.detail,
            );
        }
    }

    // Bucket 2: Missing loop-carried invariants
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "{} {}",
        color::bold_cyan("2. Missing loop-carried invariant", use_color),
        color::dim(
            &format!("({} unique pattern(s))", report.missing_loop_invariants.len()),
            use_color,
        ),
    );
    if report.missing_loop_invariants.is_empty() {
        let _ = writeln!(out, "  {gutter} {}", color::dim("none", use_color));
    } else {
        let hdr = format!(
            "{:>4} {:>8} {:>4} {:>6}  {:<32}  {}",
            "rank", "impact", "hits", "param", "canonical pattern", "back-edge / HeaderFact"
        );
        let _ = writeln!(out, "  {gutter} {}", color::dim(&hdr, use_color));
        for (i, g) in report.missing_loop_invariants.iter().take(top).enumerate() {
            let param = g.loop_param.as_deref().unwrap_or("-");
            let pat = truncate_str(&g.canonical, 32);
            let _ = writeln!(
                out,
                "  {gutter} {:>4} {:>7.1}c {:>4} {}  {:<32}  {}",
                i + 1,
                g.total_est_cyc_impact,
                g.occurrences,
                color::cyan(&format!("{param:>6}"), use_color),
                pat,
                g.detail,
            );
        }
    }

    // Bucket 3: Missing caller preconditions (`Required`)
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "{} {}",
        color::bold_magenta("3. Missing caller precondition (Required)", use_color),
        color::dim(
            &format!("({} unique contract(s))", report.missing_preconditions.len()),
            use_color,
        ),
    );
    if report.missing_preconditions.is_empty() {
        let _ = writeln!(out, "  {gutter} {}", color::dim("none", use_color));
    } else {
        let hdr = format!(
            "{:>4} {:>8} {:>4}  {:<42}  {}",
            "rank", "impact", "hits", "routine contract", "routines"
        );
        let _ = writeln!(out, "  {gutter} {}", color::dim(&hdr, use_color));
        for (i, g) in report.missing_preconditions.iter().take(top).enumerate() {
            let contract = g.required_contract.as_deref().unwrap_or(&g.detail);
            let routines_s = g.routines.iter().cloned().collect::<Vec<_>>().join(", ");
            let _ = writeln!(
                out,
                "  {gutter} {:>4} {:>7.1}c {:>4}  {:<42}  {}",
                i + 1,
                g.total_est_cyc_impact,
                g.occurrences,
                truncate_str(contract, 42),
                color::dim(&truncate_str(&routines_s, 36), use_color),
            );
        }
    }

    // Synthesized zero-axiom `rule theorem` skeletons
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "{} {}",
        color::bold_green("Synthesized rule theorem skeletons", use_color),
        color::dim(
            &format!(
                "({} new, {} subsumed by existing rules)",
                report.synthesized_rules.len(),
                report.subsumed_filtered,
            ),
            use_color,
        ),
    );
    if report.synthesized_rules.is_empty() {
        let _ = writeln!(
            out,
            "  {gutter} {}",
            color::dim("no new non-subsumed algebraic rewrites synthesized within budget", use_color),
        );
    } else {
        for r in &report.synthesized_rules {
            let ver_badge = match &r.verified {
                None => color::dim("[unverified; pass --verify]", use_color),
                Some(Ok(())) => color::bold_green("[VERIFIED zero-axiom]", use_color),
                Some(Err(e)) => color::bold_red(&format!("[VERIFY FAILED: {e}]"), use_color),
            };
            let pre_s = match &r.abduced_precond {
                Some(p) => format!("  if {p} ({:.1}%)", r.coverage_pct),
                None => String::new(),
            };
            let _ = writeln!(
                out,
                "  {gutter} #{:<2} {} ==> {}{}  {}  {}",
                r.rank,
                color::bold(&r.target, use_color),
                color::bold_green(&r.rewrite, use_color),
                color::yellow(&pre_s, use_color),
                color::dim(
                    &format!(
                        "(lat {}->{}, uops {}->{}, impact {:.1}c)",
                        r.latency_before, r.latency_after, r.uops_before, r.uops_after, r.est_cyc_impact
                    ),
                    use_color,
                ),
                ver_badge,
            );
            for line in r.rule_skeleton.lines() {
                let _ = writeln!(out, "  {gutter}   {line}");
            }
        }
    }

    if !report.subsumed_rules.is_empty() {
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "  {}",
            color::dim("Filtered (already subsumed by existing function_ir_rules.hthr):", use_color),
        );
        for r in &report.subsumed_rules {
            let by = r.subsumed_by.as_deref().unwrap_or("existing");
            let _ = writeln!(
                out,
                "  {gutter} {} ==> {}  {}",
                r.target,
                r.rewrite,
                color::dim(&format!("(subsumed by `{by}`)"), use_color),
            );
        }
    }

    out
}

fn render_group_json(g: &MinedGroup) -> String {
    let mut out = String::new();
    let _ = write!(out, "{{");
    let _ = write!(out, "\"bucket\":\"{}\",", g.bucket.as_str());
    let _ = write!(out, "\"canonical\":\"{}\",", json_escape(&g.canonical));
    let _ = write!(out, "\"occurrences\":{},", g.occurrences);
    let _ = write!(out, "\"total_est_cyc_impact\":{:.2},", g.total_est_cyc_impact);
    let _ = write!(out, "\"max_loop_depth\":{},", g.max_loop_depth);
    let kinds: Vec<String> = g.kinds.iter().map(|s| format!("\"{}\"", json_escape(s))).collect();
    let _ = write!(out, "\"kinds\":[{}],", kinds.join(","));
    let rules: Vec<String> = g
        .blocked_rules
        .iter()
        .map(|s| format!("\"{}\"", json_escape(s)))
        .collect();
    let _ = write!(out, "\"blocked_rules\":[{}],", rules.join(","));
    let routines: Vec<String> = g
        .routines
        .iter()
        .map(|s| format!("\"{}\"", json_escape(s)))
        .collect();
    let _ = write!(out, "\"routines\":[{}],", routines.join(","));
    let _ = write!(out, "\"detail\":\"{}\",", json_escape(&g.detail));
    match &g.loop_param {
        Some(v) => { let _ = write!(out, "\"loop_param\":\"{}\",", json_escape(v)); }
        None => { let _ = write!(out, "\"loop_param\":null,"); }
    }
    match &g.bound_param {
        Some(v) => { let _ = write!(out, "\"bound_param\":\"{}\",", json_escape(v)); }
        None => { let _ = write!(out, "\"bound_param\":null,"); }
    }
    match &g.backedge_idiom {
        Some(v) => { let _ = write!(out, "\"backedge_idiom\":\"{}\",", json_escape(v)); }
        None => { let _ = write!(out, "\"backedge_idiom\":null,"); }
    }
    match &g.suggested_header_fact {
        Some(v) => { let _ = write!(out, "\"suggested_header_fact\":\"{}\",", json_escape(v)); }
        None => { let _ = write!(out, "\"suggested_header_fact\":null,"); }
    }
    match &g.required_contract {
        Some(v) => { let _ = write!(out, "\"required_contract\":\"{}\",", json_escape(v)); }
        None => { let _ = write!(out, "\"required_contract\":null,"); }
    }
    let examples: Vec<String> = g
        .examples
        .iter()
        .map(|ex| {
            format!(
                "{{\"routine\":\"{}\",\"loop_depth\":{},\"expr\":\"{}\",\"known_facts\":\"{}\"}}",
                json_escape(&ex.routine_ref),
                ex.loop_depth,
                json_escape(&ex.raw_expr),
                json_escape(&ex.known_facts),
            )
        })
        .collect();
    let _ = write!(out, "\"examples\":[{}]}}", examples.join(","));
    out
}

fn render_synth_json(r: &SynthesizedRule) -> String {
    let mut out = String::new();
    let _ = write!(out, "{{");
    let _ = write!(out, "\"rank\":{},", r.rank);
    let _ = write!(out, "\"name\":\"{}\",", json_escape(&r.name));
    let _ = write!(out, "\"target\":\"{}\",", json_escape(&r.target));
    let _ = write!(out, "\"rewrite\":\"{}\",", json_escape(&r.rewrite));
    match &r.abduced_precond {
        Some(p) => { let _ = write!(out, "\"abduced_precond\":\"{}\",", json_escape(p)); }
        None => { let _ = write!(out, "\"abduced_precond\":null,"); }
    }
    let _ = write!(out, "\"coverage_pct\":{:.1},", r.coverage_pct);
    let _ = write!(out, "\"latency_before\":{},\"latency_after\":{},", r.latency_before, r.latency_after);
    let _ = write!(out, "\"uops_before\":{},\"uops_after\":{},", r.uops_before, r.uops_after);
    let _ = write!(out, "\"est_cyc_impact\":{:.2},", r.est_cyc_impact);
    let _ = write!(out, "\"occurrences\":{},", r.occurrences);
    let routines: Vec<String> = r
        .routines
        .iter()
        .map(|s| format!("\"{}\"", json_escape(s)))
        .collect();
    let _ = write!(out, "\"routines\":[{}],", routines.join(","));
    match &r.subsumed_by {
        Some(s) => { let _ = write!(out, "\"subsumed_by\":\"{}\",", json_escape(s)); }
        None => { let _ = write!(out, "\"subsumed_by\":null,"); }
    }
    match &r.verified {
        None => { let _ = write!(out, "\"verified\":null,"); }
        Some(Ok(())) => { let _ = write!(out, "\"verified\":true,"); }
        Some(Err(e)) => { let _ = write!(out, "\"verified\":false,\"verify_error\":\"{}\",", json_escape(e)); }
    }
    let _ = write!(out, "\"rule_skeleton\":\"{}\"}}", json_escape(&r.rule_skeleton));
    out
}

pub(crate) fn render_json(report: &MineReport, profile: &CoreProfile) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "{{");
    let _ = writeln!(out, "  \"schema\": \"{MINE_RULES_SCHEMA}\",");
    let _ = writeln!(out, "  \"profile\": \"{}\",", json_escape(&profile.name));
    let inputs: Vec<String> = report
        .inputs
        .iter()
        .map(|s| format!("\"{}\"", json_escape(s)))
        .collect();
    let _ = writeln!(out, "  \"inputs\": [{}],", inputs.join(", "));
    let _ = writeln!(
        out,
        "  \"summary\": {{\"functions_analyzed\": {}, \"total_blockers\": {}, \"unique_patterns\": {}, \"missing_rules\": {}, \"missing_loop_invariants\": {}, \"missing_preconditions\": {}, \"existing_rules_loaded\": {}, \"budget\": {}, \"superopt_attempted\": {}, \"synthesized\": {}, \"subsumed_filtered\": {}}},",
        report.functions_analyzed,
        report.total_blockers,
        report.unique_patterns,
        report.missing_rules.len(),
        report.missing_loop_invariants.len(),
        report.missing_preconditions.len(),
        report.existing_rules_loaded,
        report.budget,
        report.superopt_attempted,
        report.synthesized_rules.len(),
        report.subsumed_filtered,
    );
    let b1: Vec<String> = report.missing_rules.iter().map(render_group_json).collect();
    let b2: Vec<String> = report.missing_loop_invariants.iter().map(render_group_json).collect();
    let b3: Vec<String> = report.missing_preconditions.iter().map(render_group_json).collect();
    let syn: Vec<String> = report.synthesized_rules.iter().map(render_synth_json).collect();
    let sub: Vec<String> = report.subsumed_rules.iter().map(render_synth_json).collect();
    let _ = writeln!(out, "  \"missing_rules\": [{}],", b1.join(", "));
    let _ = writeln!(out, "  \"missing_loop_invariants\": [{}],", b2.join(", "));
    let _ = writeln!(out, "  \"missing_preconditions\": [{}],", b3.join(", "));
    let _ = writeln!(out, "  \"synthesized_rules\": [{}],", syn.join(", "));
    let _ = writeln!(out, "  \"subsumed_rules\": [{}]", sub.join(", "));
    let _ = writeln!(out, "}}");
    out
}

// ===========================================================================
// 8. CLI Entry Point (`heather obj mine-rules`)

pub(crate) fn run(args: &[String]) -> ExitCode {
    let stderr_color = color::stderr_enabled();
    let stdout_color = color::stdout_enabled();

    let mut inputs: Vec<String> = Vec::new();
    let mut fn_filters: Vec<String> = Vec::new();
    let mut budget: usize = 8;
    let mut max_len: usize = 3;
    let mut width: u8 = 64;
    let mut cpu_name: Option<String> = None;
    let mut rules_path: Option<PathBuf> = None;
    let mut verify = false;
    let mut cache_dir: Option<String> = None;
    let mut top: usize = 10;
    let mut json_out = false;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--fn" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("{}: `--fn` needs a function name", color::error_label(stderr_color));
                    return ExitCode::from(2);
                }
                fn_filters.push(args[i].clone());
            }
            "--budget" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("{}: `--budget` needs a count", color::error_label(stderr_color));
                    return ExitCode::from(2);
                }
                match args[i].parse::<usize>() {
                    Ok(n) => budget = n,
                    Err(_) => {
                        eprintln!("{}: invalid `--budget` value `{}`", color::error_label(stderr_color), args[i]);
                        return ExitCode::from(2);
                    }
                }
            }
            "--max-len" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("{}: `--max-len` needs a count (1..=4)", color::error_label(stderr_color));
                    return ExitCode::from(2);
                }
                match args[i].parse::<usize>() {
                    Ok(n) if (1..=4).contains(&n) => max_len = n,
                    _ => {
                        eprintln!("{}: `--max-len` must be in 1..=4", color::error_label(stderr_color));
                        return ExitCode::from(2);
                    }
                }
            }
            "--width" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("{}: `--width` needs 8, 16, 32, or 64", color::error_label(stderr_color));
                    return ExitCode::from(2);
                }
                match args[i].parse::<u8>() {
                    Ok(w @ (8 | 16 | 32 | 64)) => width = w,
                    _ => {
                        eprintln!("{}: `--width` must be 8, 16, 32, or 64", color::error_label(stderr_color));
                        return ExitCode::from(2);
                    }
                }
            }
            "--cpu" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("{}: `--cpu` needs a profile name", color::error_label(stderr_color));
                    return ExitCode::from(2);
                }
                cpu_name = Some(args[i].clone());
            }
            "--rules" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("{}: `--rules` needs a file path", color::error_label(stderr_color));
                    return ExitCode::from(2);
                }
                rules_path = Some(PathBuf::from(&args[i]));
            }
            "--verify" => verify = true,
            "--cache-dir" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("{}: `--cache-dir` needs a directory", color::error_label(stderr_color));
                    return ExitCode::from(2);
                }
                cache_dir = Some(args[i].clone());
            }
            "--top" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("{}: `--top` needs a count", color::error_label(stderr_color));
                    return ExitCode::from(2);
                }
                match args[i].parse::<usize>() {
                    Ok(n) => top = n.max(1),
                    Err(_) => {
                        eprintln!("{}: invalid `--top` value `{}`", color::error_label(stderr_color), args[i]);
                        return ExitCode::from(2);
                    }
                }
            }
            "--json" => json_out = true,
            flag if flag.starts_with('-') && flag != "-" => {
                eprintln!("{}: unknown option `{flag}`", color::error_label(stderr_color));
                eprintln!("{USAGE}");
                return ExitCode::from(2);
            }
            pos => inputs.push(pos.to_string()),
        }
        i += 1;
    }

    if inputs.is_empty() {
        eprintln!("{}: at least one `.json` or `.hthr` input is required", color::error_label(stderr_color));
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    }

    let profile = match cpu_name.as_deref() {
        None => CoreProfile::zen3(),
        Some(name) => match CoreProfile::by_name(name) {
            Ok(p) => p,
            Err(msg) => {
                eprintln!("{}: {msg}", color::error_label(stderr_color));
                return ExitCode::from(2);
            }
        },
    };

    let mut docs = Vec::new();
    for inp in &inputs {
        if inp == "-" {
            use std::io::Read as _;
            let mut buf = String::new();
            if let Err(e) = std::io::stdin().read_to_string(&mut buf) {
                eprintln!("{}: reading stdin: {e}", color::error_label(stderr_color));
                return ExitCode::from(1);
            }
            match parse_explain_json_str("<stdin>", &buf) {
                Ok(mut d) => docs.append(&mut d),
                Err(e) => {
                    eprintln!("{}: {e}", color::error_label(stderr_color));
                    return ExitCode::from(1);
                }
            }
            continue;
        }
        let path = Path::new(inp);
        if path.extension().and_then(|e| e.to_str()) == Some("hthr") {
            match gather_from_hthr(path, &fn_filters, cache_dir.as_deref()) {
                Ok(mut d) => docs.append(&mut d),
                Err(e) => {
                    eprintln!("{}: {e}", color::error_label(stderr_color));
                    return ExitCode::from(1);
                }
            }
        } else {
            let text = match std::fs::read_to_string(path) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("{}: reading `{inp}`: {e}", color::error_label(stderr_color));
                    return ExitCode::from(1);
                }
            };
            match parse_explain_json_str(inp, &text) {
                Ok(mut d) => docs.append(&mut d),
                Err(e) => {
                    eprintln!("{}: {e}", color::error_label(stderr_color));
                    return ExitCode::from(1);
                }
            }
        }
    }

    let existing = ExistingRuleIndex::load(rules_path.as_deref());
    let cfg = MineConfig {
        budget,
        max_len,
        width,
        verify,
        cache_dir,
        profile: profile.clone(),
    };
    let report = mine_corpus(&docs, &existing, &cfg);

    if json_out {
        print!("{}", render_json(&report, &profile));
    } else {
        print!("{}", render_terminal(&report, &profile, top, stdout_color));
    }

    if verify && report.synthesized_rules.iter().any(|r| matches!(r.verified, Some(Err(_)))) {
        return ExitCode::from(1);
    }
    ExitCode::SUCCESS
}

// ===========================================================================
// 9. Unit Tests

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_parser_handles_objects_arrays_escapes_and_ndjson() {
        let raw = r#"
        {"schema": "heather.perf.explain.v1", "module": "m", "function": "f",
         "signature": "f(xs: &[u64], cap: u64) -> u64", "program_bytes": 120,
         "certified": true,
         "optimizer": {
           "counts": {"prunes": 2},
           "blocked_opportunities": [
             {"routine": 0, "kind": "rule_miss", "loop_depth": 1,
              "expr": "t40 = (t12 >> 3) << 3", "blocked_rules": ["mask_low"],
              "known_facts": "t12 within 0 ..= 100", "est_cyc_impact": 18.5,
              "suggestion": "use mask"}
           ]
         }}
        "#;
        let docs = parse_explain_json_str("test.json", raw).expect("valid explain json");
        assert_eq!(docs.len(), 1);
        assert_eq!(docs[0].module, "m");
        assert_eq!(docs[0].function, "f");
        assert_eq!(docs[0].blocked.len(), 1);
        assert_eq!(docs[0].blocked[0].expr, "t40 = (t12 >> 3) << 3");
        assert!((docs[0].blocked[0].est_cyc_impact - 18.5).abs() < 1e-6);

        // Array of two docs
        let arr_raw = format!("[{raw}, {raw}]");
        let arr_docs = parse_explain_json_str("arr.json", &arr_raw).expect("array explain json");
        assert_eq!(arr_docs.len(), 2);
    }

    #[test]
    fn alpha_normalization_deduplicates_different_ssa_ids() {
        let a = normalize_expr("t40 = (t12 >> 3) << 3", "t12 within 0 ..= 100");
        let b = normalize_expr("t99 = (t5 >> 3) << 3", "t5 within 0 ..= 100");
        assert_eq!(a.canonical, "(x >> 3) << 3");
        assert_eq!(b.canonical, "(x >> 3) << 3");
        assert_eq!(a.normalized_known, "x within 0 ..= 100");
        assert_eq!(b.normalized_known, "x within 0 ..= 100");
    }

    #[test]
    fn discovers_owned_fns_ignoring_comments() {
        let src = r#"
        // owned fn fake_commented(x: u64) -> u64
        owned fn alpha(a: &[u64], cap: u64) -> u64 { cap }
        pub owned fn beta(x: u64) -> u64 { x }
        fn regular_fn(x: Nat) -> Nat { x }
        "#;
        assert_eq!(discover_owned_fns(src), vec!["alpha".to_string(), "beta".to_string()]);
    }

    #[test]
    fn classifies_three_buckets_synthesizes_and_filters_subsumed() {
        let raw = r#"[
          {
            "schema": "heather.perf.explain.v1",
            "module": "mod_a",
            "function": "probe",
            "signature": "probe(ctrl: &[u64], kv: &[u64], key: u64) -> u64",
            "program_bytes": 240,
            "certified": false,
            "optimizer": {
              "counts": {"prunes": 1},
              "blocked_opportunities": [
                {"routine": 0, "kind": "rule_miss", "loop_depth": 1, "expr": "t30 = (t10 >> 3) << 3", "blocked_rules": ["shift_roundtrip"], "known_facts": "", "est_cyc_impact": 40.0, "suggestion": ""},
                {"routine": 0, "kind": "rule_miss", "loop_depth": 1, "expr": "t31 = t11 + 0", "blocked_rules": ["add_identity"], "known_facts": "", "est_cyc_impact": 30.0, "suggestion": ""},
                {"routine": 0, "kind": "unpruned_branch", "loop_depth": 1, "expr": "t80 = t60 < t55", "blocked_rules": ["prune_branch"], "known_facts": "", "est_cyc_impact": 60.0, "suggestion": ""},
                {"routine": 0, "kind": "unpruned_branch", "loop_depth": 0, "expr": "t8 = t1 == 0", "blocked_rules": ["prune_branch"], "known_facts": "", "est_cyc_impact": 7.5, "suggestion": ""},
                {"routine": 0, "kind": "unpruned_branch", "loop_depth": 1, "expr": "t146 = (((t71 << 3) + (t140.ctz(t140) >> 3)) << 1) < t67", "blocked_rules": ["prune_branch"], "known_facts": "", "est_cyc_impact": 60.0, "suggestion": ""}
              ]
            }
          },
          {
            "schema": "heather.perf.explain.v1",
            "module": "mod_b",
            "function": "probe2",
            "signature": "probe2(buf: &[u64], cap: u64) -> u64",
            "program_bytes": 180,
            "certified": true,
            "optimizer": {
              "counts": {"prunes": 2},
              "blocked_opportunities": [
                {"routine": 0, "kind": "rule_miss", "loop_depth": 1, "expr": "t99 = (t5 >> 3) << 3", "blocked_rules": ["shift_roundtrip"], "known_facts": "", "est_cyc_impact": 25.0, "suggestion": ""}
              ]
            }
          }
        ]"#;
        let docs = parse_explain_json_str("corpus.json", raw).expect("parse corpus");
        let existing = ExistingRuleIndex::parse_source(
            "rule theorem add_zero(...) {}\n",
        );
        let cfg = MineConfig {
            budget: 8,
            max_len: 2,
            width: 64,
            verify: false,
            cache_dir: None,
            profile: CoreProfile::zen3(),
        };
        let report = mine_corpus(&docs, &existing, &cfg);
        assert_eq!(report.functions_analyzed, 2);
        assert_eq!(report.total_blockers, 6);
        // `(x >> 3) << 3` deduplicated across mod_a and mod_b (40 + 25 = 65c, 2 hits)
        assert_eq!(report.missing_rules.len(), 2);
        assert_eq!(report.missing_rules[0].canonical, "(x >> 3) << 3");
        assert_eq!(report.missing_rules[0].occurrences, 2);
        assert!((report.missing_rules[0].total_est_cyc_impact - 65.0).abs() < 1e-6);

        // Bucket 2: `t60 < t55`
        assert_eq!(report.missing_loop_invariants.len(), 1);
        assert_eq!(report.missing_loop_invariants[0].loop_param.as_deref(), Some("t60"));
        assert_eq!(report.missing_loop_invariants[0].bound_param.as_deref(), Some("t55"));

        // Bucket 3: `ctrl.len() > 0` AND `16 * ctrl.len() <= kv.len()`
        assert_eq!(report.missing_preconditions.len(), 2);
        assert!(report
            .missing_preconditions
            .iter()
            .any(|g| g.required_contract.as_deref() == Some("Required: 16 * ctrl.len() <= kv.len()")));
        assert!(report
            .missing_preconditions
            .iter()
            .any(|g| g.required_contract.as_deref() == Some("Required: ctrl.len() > 0")));

        // Superopt synthesized `(x >> 3) << 3 ==> (x & 0xfffffffffffffff8)` as NEW,
        // and filtered `x + 0 ==> x` as subsumed by `add_zero`!
        assert_eq!(report.synthesized_rules.len(), 1);
        assert!(report.synthesized_rules[0].rewrite.contains('&'));
        assert!(report.synthesized_rules[0].rule_skeleton.contains("rule theorem "));
        assert!(report.synthesized_rules[0].rule_skeleton.contains("by bv_decide()"));
        assert_eq!(report.subsumed_filtered, 1);
        assert_eq!(report.subsumed_rules[0].subsumed_by.as_deref(), Some("add_zero"));

        // Plain vs ANSI terminal parity + JSON validity.
        let plain = render_terminal(&report, &cfg.profile, 10, false);
        let ansi = render_terminal(&report, &cfg.profile, 10, true);
        assert!(!plain.contains('\x1b'));
        assert!(ansi.contains('\x1b'));
        assert_eq!(color::strip_ansi(&ansi), plain);

        let js = render_json(&report, &cfg.profile);
        let parsed = parse_json_values(&js).expect("valid mine_rules json");
        assert_eq!(parsed.len(), 1);
        assert_eq!(
            parsed[0].as_obj().unwrap().get("schema").and_then(JsonVal::as_str),
            Some(MINE_RULES_SCHEMA)
        );
    }
}
