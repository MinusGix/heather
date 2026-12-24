//! One declaration in detail: a tree of what was done for it, and the
//! definitions that the kernel opened.
use super::{Write, now, text};
use std::{cell::RefCell, collections::BTreeMap, sync::OnceLock};

/// The module and the declaration in it.
static WATCHED: OnceLock<(String, String)> = OnceLock::new();
thread_local! { static TREE: RefCell<Option<Tree>> = const { RefCell::new(None) } }
/// Spans shorter than this are only counted, unless something is known about them.
const BRIEF: u64 = 20_000;
const NONE: usize = usize::MAX;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Outcome {
    #[default]
    Done,
    /// It ended with an error.
    Failed,
    /// It went well, but what it did was taken back.
    Undone,
}

#[derive(Clone, Debug, Default)]
pub struct Span {
    /// The span around it, or `usize::MAX`.
    pub parent: usize,
    pub name: &'static str,
    pub detail: String,
    /// Where it is written, in bytes from the start of the file.
    pub at: Option<(u32, u32)>,
    pub start: u64,
    pub end: u64,
    /// Steps of the elaborator and of the kernel, with the spans inside.
    pub steps: u64,
    pub kernel: u64,
    pub outcome: Outcome,
    /// Equal for the same question, asked again. Zero says nothing.
    pub key: u64,
    /// How many spans in here were too brief to keep.
    pub brief: u32,
}
/// How often a definition was opened, and the steps and nanoseconds from there to the next one.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Opened { pub times: u64, pub steps: u64, pub time: u64 }

#[derive(Clone, Debug, Default)]
pub struct Tree {
    pub name: String,
    pub spans: Vec<Span>,
    /// By what the kernel was doing and by the name of the definition.
    pub opened: BTreeMap<(&'static str, String), Opened>,
    open: Vec<usize>,
}

/// Look closely at one declaration of a module, by its full name or by the end
/// of it. The module is then checked again even if nothing changed.
pub fn watch(module: &str, name: &str) {
    let _ = WATCHED.set((module.into(), name.into()));
}
/// Whether this module has to be checked, because it has what is watched.
pub fn rechecks(module: &str) -> bool { WATCHED.get().is_some_and(|w| w.0 == module) }
/// Whether this thread is in the watched declaration. Details that cost
/// something should only be worked out then.
pub fn watched() -> bool { WATCHED.get().is_some() && TREE.with_borrow(Option::is_some) }

pub(super) fn begin(module: &str, name: &str) -> bool {
    let Some((wanted, what)) = WATCHED.get() else { return false };
    let named = name.strip_suffix(what.as_str()).is_some_and(|rest| rest.is_empty() || rest.ends_with("::"));
    if wanted != module || !named || watched() { return false }
    let mut tree = Tree { name: name.into(), ..Tree::default() };
    tree.begin("declaration", None, String::new());
    TREE.set(Some(tree));
    true
}
pub(super) fn end() -> Option<Tree> {
    let mut tree = TREE.take()?;
    tree.close(0);
    Some(tree)
}

impl Tree {
    fn begin(&mut self, name: &'static str, at: Option<(u32, u32)>, detail: String) -> usize {
        let parent = self.open.last().copied().unwrap_or(NONE);
        self.spans.push(Span { parent, name, detail, at, start: now(), ..Span::default() });
        self.open.push(self.spans.len() - 1);
        self.spans.len() - 1
    }
    /// End this span and all that are still open in it.
    fn close(&mut self, span: usize) {
        if !self.open.contains(&span) { return }
        while let Some(i) = self.open.pop() {
            self.spans[i].end = now();
            let s = &self.spans[i];
            let plain = s.end - s.start < BRIEF && s.key == 0 && s.outcome == Outcome::Done;
            if plain && i + 1 == self.spans.len() && s.parent != NONE {
                let (parent, inside, kernel) = (s.parent, s.brief, s.kernel);
                self.spans.pop();
                self.spans[parent].brief += inside + 1;
                self.spans[parent].kernel += kernel;
            } else if s.parent != NONE {
                let (parent, kernel) = (s.parent, s.kernel);
                self.spans[parent].kernel += kernel;
            }
            if i == span { return }
        }
    }

    /// `{"name", "spans": [[parent, name, detail, from, to, start, end, steps,
    /// kernel steps, outcome, key, brief]], "opened": [[doing, name, times, steps]]}`.
    /// What has no parent or no place in the source says -1.
    pub(super) fn json(&self, out: &mut String) {
        out.push_str("{\"name\":");
        text(out, &self.name);
        out.push_str(",\"spans\":[");
        for (i, s) in self.spans.iter().enumerate() {
            let parent = if s.parent == NONE { -1 } else { s.parent as i64 };
            write!(out, "{}[{parent},\"{}\",", if i == 0 { "\n" } else { ",\n" }, s.name).unwrap();
            text(out, &s.detail);
            let (from, to) = s.at.map_or((-1, -1), |(a, b)| (i64::from(a), i64::from(b)));
            // Not every reader of JSON keeps 64 bits, and the key is only compared.
            write!(out, ",{from},{to},{},{},{},{},{},\"{:x}\",{}]", s.start, s.end, s.steps, s.kernel, s.outcome as u8, s.key, s.brief).unwrap();
        }
        out.push_str("],\"opened\":[");
        for (i, ((doing, name), n)) in self.opened.iter().enumerate() {
            write!(out, "{}[\"{doing}\",", if i == 0 { "\n" } else { ",\n" }).unwrap();
            text(out, name);
            write!(out, ",{},{},{}]", n.times, n.steps, n.time).unwrap();
        }
        out.push_str("]}");
    }
}

/// Part of the work on the watched declaration, until this is dropped.
#[must_use]
pub struct SpanGuard(Option<usize>);
/// Begin a part. This does nothing unless [watched].
pub fn span(name: &'static str, at: Option<(u32, u32)>, detail: impl FnOnce() -> String) -> SpanGuard {
    if !watched() { return SpanGuard(None) }
    // It may look at terms, which can be work of its own.
    let detail = detail();
    SpanGuard(TREE.with_borrow_mut(|tree| tree.as_mut().map(|t| t.begin(name, at, detail))))
}
impl SpanGuard {
    pub fn is_on(&self) -> bool { self.0.is_some() }
    /// How it went, and how many steps of the elaborator it took.
    pub fn end(self, outcome: Outcome, steps: u64) {
        let Some(i) = self.0 else { return };
        TREE.with_borrow_mut(|tree| if let Some(s) = tree.as_mut().and_then(|t| t.spans.get_mut(i)) {
            (s.outcome, s.steps) = (outcome, steps);
        });
    }
}
impl Drop for SpanGuard {
    fn drop(&mut self) {
        if let Some(i) = self.0 { TREE.with_borrow_mut(|tree| if let Some(t) = tree { t.close(i) }) }
    }
}

/// Say more about the innermost open span: its text, a key that is the same
/// for the same question, how it went and the steps of the elaborator.
pub fn annotate(detail: String, key: u64, outcome: Outcome, steps: u64) {
    TREE.with_borrow_mut(|tree| if let Some(t) = tree && let Some(&i) = t.open.last() {
        let s = &mut t.spans[i];
        (s.detail, s.key, s.outcome, s.steps) = (detail, key, outcome, steps);
    });
}

/// The kernel opened these definitions while `doing` something, in the
/// innermost open span. `steps` are all that it took, with those before the first.
pub fn opened(doing: &'static str, steps: u64, found: impl IntoIterator<Item = (String, Opened)>) {
    TREE.with_borrow_mut(|tree| if let Some(t) = tree {
        if let Some(&i) = t.open.last() { t.spans[i].kernel += steps; }
        for (name, n) in found {
            let all = t.opened.entry((doing, name)).or_default();
            (all.times, all.steps, all.time) = (all.times + n.times, all.steps + n.steps, all.time + n.time);
        }
    });
}

#[test]
fn a_watched_declaration_is_a_tree() {
    let _turn = super::turn();
    super::start();
    watch("m", "f");
    let sleep = || std::thread::sleep(std::time::Duration::from_micros(50));
    {
        let _job = super::job("module", || "m".into());
        // Neither the end of another name nor another declaration.
        for name in ["g", "N::ff"] { let _d = super::declaration(|| name.into()); assert!(!watched()); }
        let _d = super::declaration(|| "N::f".into());
        assert!(watched());
        let outer = span("check", Some((3, 9)), || "f(x)".into());
        {
            let _tactic = super::phase_of("tactic", "ring");
            sleep();
            opened("questions", 7, [("beq".into(), Opened { times: 2, steps: 5, time: 30 })]);
        }
        { let _brief = span("check", None, String::new); }
        for _ in 0..2 { let _asked = span("ask", None, String::new); annotate("1 + 1".into(), 42, Outcome::Failed, 0); }
        outer.end(Outcome::Undone, 12);
    }
    // A job of the same name on another thread, or of another module, isn't it.
    { let _job = super::job("module", || "other".into()); let _d = super::declaration(|| "f".into()); assert!(!watched()); }
    let jobs: Vec<_> = super::take().into_iter().filter(|j| j.name == "m" || j.name == "other").collect();
    let [tree] = &jobs.iter().flat_map(|j| &j.trees).collect::<Vec<_>>()[..] else { panic!("{jobs:?}") };
    let row = |s: &Span| (s.parent, s.name, s.detail.clone(), s.outcome, s.kernel);
    assert_eq!(tree.name, "N::f");
    assert_eq!(tree.spans.iter().map(row).collect::<Vec<_>>(), [
        (NONE, "declaration", String::new(), Outcome::Done, 7),
        (0, "check", "f(x)".into(), Outcome::Undone, 7),
        (1, "tactic", "ring".into(), Outcome::Done, 7),
        (1, "ask", "1 + 1".into(), Outcome::Failed, 0),
        (1, "ask", "1 + 1".into(), Outcome::Failed, 0),
    ]);
    assert_eq!((tree.spans[1].steps, tree.spans[1].brief, tree.spans[1].at), (12, 1, Some((3, 9))));
    assert_eq!(tree.opened[&("questions", "beq".into())], Opened { times: 2, steps: 5, time: 30 });
    assert!(tree.spans.iter().all(|s| s.end >= s.start));
    assert!(super::json(&jobs).contains(r#""opened":["#));
}
