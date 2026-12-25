//! What the optimizer says about the functions of a build, for a person or a script.
//!
//! `lib/native/optimize/report.hthr` gives a line for each thing, with a tab between its fields.
//! This adds the place in the source, and prints one line for each function, all about one of
//! them, or JSON.
use super::native::STEPS;
use std::collections::{BTreeMap, BTreeSet};

/// What the innermost loop does in a round, the dearest way, and what that costs by the prices of the
/// optimizer. Without a loop, all of the function.
#[derive(Default)]
struct Round { loops: usize, cost: usize, operations: usize, loads: usize, stores: usize, tests: usize }

struct Line {
    /// `step`, `known`, `loop`, `mark`, `fact`, `test` or `left`.
    kind: String,
    /// How many loops are around it, and about how many cycles it saves each time. For a rule that is
    /// the gain of this use, by the prices of the optimizer.
    loops: usize,
    saves: usize,
    /// It is about loaded words, so whether it holds depends on the input.
    data: bool,
    what: String,
    says: String,
    rule: String,
    needs: String,
    place: Option<Place>,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Place { pub file: String, pub line: usize, pub column: usize }

/// `routine` says why `heather build` didn't write it into the function that calls it, and `steps` is what the kernel
/// needed to compile it.
pub(super) struct Report { pub name: String, pub path: String, pub routine: Option<String>, steps: u64, before: Round, after: Round, rules: Vec<String>, lines: Vec<Line>, pub remarks: Vec<String> }

/// What the source says of a value: where it is and how it is written there, if that is clear, and the names
/// of the variables in it.
pub(super) struct Found { pub at: Option<(Place, String)>, pub names: Vec<(String, String)> }

/// The longest expression that a line shows whole.
const SHOWN: usize = 60;

impl Report {
    pub(super) fn read(path: &str, steps: u64, text: &str, find: impl Fn(&str, usize) -> Option<Found>) -> Option<Self> {
        // The steps are about the code as it was, and the rest about what the optimizer made of it. In
        // each of the two, a name that one line finds for a value is good for all. The places of
        // parameters are the same in both.
        let params = text.lines().next()?.strip_prefix("params\t")?.parse::<usize>().ok()?;
        let is_param = |v: &str| v.strip_prefix('v').and_then(|n| n.parse::<usize>().ok()).is_some_and(|n| n < params);
        let made = |kind: &str| matches!(kind, "fact" | "test" | "left");
        let mut known: BTreeMap<(bool, String), Option<String>> = BTreeMap::new();
        for line in text.lines() {
            let mut fields = line.split('\t');
            let (Some(kind), Some(found)) = (fields.next(), fields.nth(3).and_then(|what| find(what, params))) else { continue };
            for (v, name) in found.names {
                for after in [false, true] {
                    if after != made(kind) && !is_param(&v) { continue }
                    known.entry((after, v.clone())).and_modify(|n| if n.as_ref() != Some(&name) { *n = None }).or_insert(Some(name.clone()));
                }
            }
        }
        let known = [false, true].map(|after| known.iter().filter(|(k, _)| k.0 == after).filter_map(|(k, n)| Some((k.1.clone(), n.clone()?))).collect::<Vec<_>>());
        let (mut before, mut after, mut lines, mut said) = (Round::default(), Round::default(), vec![], BTreeSet::new());
        let rules = text.lines().nth(1)?.strip_prefix("rules")?.split('\t').filter(|r| !r.is_empty()).map(str::to_owned).collect();
        for line in text.lines().skip(2) {
            let fields: Vec<_> = line.split('\t').collect();
            let number = |i: usize| fields.get(i)?.parse::<usize>().ok();
            if let "before" | "after" = fields[0] {
                let round = Round { loops: number(1)?, cost: number(2)?, operations: number(3)?, loads: number(4)?, stores: number(5)?, tests: number(6)? };
                if fields[0] == "before" { before = round } else { after = round }
                continue
            }
            let &[kind, _, _, data, what, says, rule, needs] = &fields[..] else { return None };
            let found = find(what, params);
            let names = &[found.as_ref().map_or(&[][..], |f| &f.names), &known[usize::from(made(kind))]].concat()[..];
            let what = found.as_ref().and_then(|f| Some(&f.at.as_ref()?.1)).filter(|t| !t.contains('\n') && t.chars().count() <= SHOWN).cloned().unwrap_or_else(|| renamed(what, names));
            let line = Line { kind: kind.into(), loops: number(1)?, saves: number(2)?, data: data == "data", what, says: renamed(says, names), rule: rule.into(), needs: renamed(needs, names), place: found.and_then(|f| Some(f.at?.0)) };
            if said.insert((line.kind.clone(), line.what.clone(), line.says.clone(), line.needs.clone(), line.place.clone())) { lines.push(line) }
        }
        Some(Self { name: short_name(path).into(), path: path.into(), routine: None, steps, before, after, rules, lines, remarks: vec![] })
    }

    fn of(&self, kinds: &[&str]) -> impl Iterator<Item = &Line> { self.lines.iter().filter(move |l| kinds.contains(&l.kind.as_str())) }

    /// All about this function.
    pub(super) fn long(&self) -> String {
        let own = self.routine.as_ref().map_or(String::new(), |why| format!("  a routine of its own, since {why}\n"));
        let mut out = format!("{}\n{own}  {}\n", self.path, match self.before.loops {
            0 => format!("no loop: {} operations at most before, and {} after", self.before.operations, self.after.operations),
            n => format!("a round of the innermost loop{}: {} operations at most before, and {} after", if n > 1 { format!(", {n} deep") } else { String::new() }, self.before.operations, self.after.operations),
        });
        let mut part = |title: &str, none: &str, lines: Vec<String>| {
            if !lines.is_empty() { out += &format!("\n  {title}\n{}", lines.concat()) } else if !none.is_empty() { out += &format!("\n  {title}\n    {none}\n") }
        };
        let whole = |lines: &mut dyn Iterator<Item = &Line>| lines.map(|l| format!("    {}{}\n", l.at(), l.sentence())).collect::<Vec<_>>();
        let gains = |lines: &mut dyn Iterator<Item = &Line>| lines.map(|l| format!("    {}{}\n", l.at(), l.with_gain())).collect::<Vec<_>>();
        part("did", "nothing", gains(&mut self.of(&["known", "step", "loop"])));
        part("was asked for, and changed nothing", "", whole(&mut self.of(&["mark"])));
        let deep = self.after.loops;
        part(if deep > 0 { "is left in a round" } else { "is left" }, "no load, store, division or test", whole(&mut self.of(&["left"]).filter(|l| l.loops == deep)));
        part("would help", "no fact that a rule asks for is missing", gains(&mut self.of(&["fact", "test"]).filter(|l| !l.data)));
        part("stays one by one", "", self.remarks.iter().map(|r| format!("    {r}\n")).collect());
        part("would help, but depends on what is in a buffer", "", gains(&mut self.of(&["fact"]).filter(|l| l.data)));
        out
    }

    fn left(&self) -> String {
        let counted = [(self.after.loads, "load"), (self.after.stores, "store"), (self.after.tests, "test")];
        let parts: Vec<_> = counted.iter().filter(|c| c.0 > 0).map(|&(n, what)| format!("{n} {what}{}", if n == 1 { "" } else { "s" })).collect();
        if parts.is_empty() { "no load, store or test".into() } else { parts.join(", ") }
    }
}

impl Line {
    fn at(&self) -> String { self.place.as_ref().map_or(String::new(), |p| format!("{}:{}:{}: ", p.file, p.line, p.column)) }

    fn head(&self) -> String { self.expression(SHOWN) }

    fn expression(&self, most: usize) -> String { if self.what.is_empty() { String::new() } else { format!("`{}`", cut(&self.what, most)) } }

    fn sentence(&self) -> String {
        let part = |before: &str, x: &str, after: &str| if x.is_empty() { String::new() } else { format!("{before}{x}{after}") };
        format!("{}{}{}{}", self.head(), self.says, part(" by the rule `", &self.rule, "`"), part(", if this is known: ", &self.needs, ""))
    }

    fn gain(&self) -> String {
        format!("about {} cycle{}{}", self.saves, if self.saves == 1 { "" } else { "s" }, match self.loops { 0 => String::new(), 1 => " in each round".into(), n => format!(" in each round, {n} loops deep") })
    }

    fn with_gain(&self) -> String { if self.saves == 0 { self.sentence() } else { format!("{}. That {} {}", self.sentence(), if let "fact" | "test" = self.kind.as_str() { "would save" } else { "saves" }, self.gain()) } }

    fn json(&self) -> String {
        let place = self.place.as_ref().map_or("null".into(), |p| format!(r#"{{"file":{},"line":{},"column":{}}}"#, quoted(&p.file), p.line, p.column));
        format!(r#"{{"kind":{},"place":{place},"what":{},"says":{},"rule":{},"needs":{},"loops_deep":{},"saves":{},"about_data":{}}}"#,
            quoted(&self.kind), quoted(&self.what), quoted(self.says.trim()), quoted(&self.rule), quoted(&self.needs), self.loops, self.saves, self.data)
    }
}

fn short_name(path: &str) -> &str { path.rsplit("::").next().unwrap_or(path) }

/// One line for each function, and the three things that would help most.
pub(super) fn short(reports: &[Report]) -> String {
    let name = |r: &Report| if reports.iter().filter(|q| q.name == r.name).count() > 1 { r.path.clone() } else { r.name.clone() };
    let mut rows = vec![["".into(), "a round".into(), "what saved most".into(), "left in a round".into()]];
    for r in reports {
        let steps: Vec<_> = r.of(&["known", "step", "loop"]).collect();
        let most = match (steps.iter().find(|l| l.saves > 0), steps.len()) {
            (_, 0) => "nothing".into(),
            (None, 1) => "one small step".into(),
            (None, n) => format!("{n} small steps"),
            (Some(l), n) => {
                let line = l.place.as_ref().map_or(String::new(), |p| format!(" (line {})", p.line));
                let more = if n > 1 { format!(", and {} more", n - 1) } else { String::new() };
                format!("{}{line}{more}", cut(&format!("{}{}", l.expression(SHOWN / 2), l.says), SHOWN + 10))
            }
        };
        rows.push([name(r), format!("{} → {}{}", r.before.operations, r.after.operations, if r.before.loops == 0 { ", no loop" } else { "" }), most, r.left()]);
    }
    let wide: Vec<_> = (0..4).map(|i| rows.iter().map(|r| r[i].chars().count()).max().unwrap_or(0)).collect();
    let mut out: String = rows.iter().map(|r| {
        let line: String = r.iter().zip(&wide).map(|(cell, w)| format!("{cell}{}", " ".repeat(w - cell.chars().count() + 3))).collect();
        format!("{}\n", line.trim_end())
    }).collect();
    for (r, why) in reports.iter().filter_map(|r| Some((r, r.routine.as_ref()?))) { out += &format!("\n{} is a routine of its own, since {why}\n", name(r)) }
    // One more rule, or one more line in the source, can be too much for these.
    for r in reports.iter().filter(|r| r.steps > STEPS / 4 * 3) { out += &format!("\nthe proof for {} takes {} of the {} million steps that it may take\n", name(r), r.steps / 1_000_000, STEPS / 1_000_000) }
    // The best of each function. Its lines are sorted.
    let mut help: Vec<_> = reports.iter().filter_map(|r| Some((r, r.of(&["fact", "test"]).find(|l| !l.data && l.saves > 0)?))).collect();
    help.sort_by_key(|(_, l)| std::cmp::Reverse((l.loops, l.saves)));
    if !help.is_empty() { out += "\nwould help most\n" }
    for (r, l) in help.iter().take(3) {
        let at = if l.place.is_some() { l.at() } else { format!("{}: ", name(r)) };
        let what = cut(&format!("{}{}", l.head(), l.says), 2 * SHOWN);
        out += &format!("  {at}{what}{}\n    saves {}\n", if l.needs.is_empty() { String::new() } else { format!(", if {} is known", l.needs) }, l.gain());
    }
    if let Some(r) = reports.first() { out += &format!("\n`--report={}` says all about one function, and `--report --json` all about each.\n", name(reports.iter().find(|r| !r.lines.is_empty()).unwrap_or(r))) }
    out
}

pub(super) fn json(reports: &[Report], processor: &str) -> String {
    let round = |r: &Round| format!(r#"{{"loops_deep":{},"cost":{},"operations":{},"loads":{},"stores":{},"tests":{}}}"#, r.loops, r.cost, r.operations, r.loads, r.stores, r.tests);
    let all: Vec<_> = reports.iter().map(|r| {
        let lines: Vec<_> = r.lines.iter().map(Line::json).collect();
        format!(r#"{{"function":{},"processor":{},"routine":{},"steps":{},"before":{},"after":{},"rules":[{}],"lines":[{}],"one_by_one":[{}]}}"#, quoted(&r.path), quoted(processor), r.routine.as_ref().map_or("null".into(), |why| quoted(why)), r.steps, round(&r.before), round(&r.after), r.rules.iter().map(|r| quoted(r)).collect::<Vec<_>>().join(","), lines.join(","), r.remarks.iter().map(|r| quoted(r)).collect::<Vec<_>>().join(","))
    }).collect();
    format!("[{}]\n", all.join(",\n"))
}

fn cut(text: &str, most: usize) -> String {
    if text.chars().count() <= most { return text.into() }
    text.chars().take(most - 1).chain(['…']).collect()
}

fn quoted(text: &str) -> String {
    let mut out = String::from('"');
    for c in text.chars() {
        match c {
            '"' | '\\' => { out.push('\\'); out.push(c) }
            c if c < ' ' => out += &format!("\\u{:04x}", c as u32),
            c => out.push(c),
        }
    }
    out + "\""
}

/// The text with other names for some variables.
fn renamed(text: &str, names: &[(String, String)]) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(start) = rest.find(|c: char| c.is_alphanumeric() || c == '_') {
        let word = rest[start..].split(|c: char| !(c.is_alphanumeric() || c == '_')).next().unwrap_or_default();
        out += &rest[..start];
        // What part of the code brings a value says nothing to a reader.
        let place = || word.split_once('_').map_or(word, |(v, part)| if v.len() > 1 && v[1..].bytes().chain(part.bytes()).all(|b| b.is_ascii_digit()) && v.starts_with('v') { v } else { word });
        out += names.iter().find(|n| n.0 == word).map_or_else(place, |n| &n.1);
        rest = &rest[start + word.len()..];
    }
    out + rest
}
