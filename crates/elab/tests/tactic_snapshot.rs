//! The `Snapshot` request (docs/tactics/tactic-reflection-and-snapshot-design.md
//! §2.1): the goal, its locals' types and further roots read as one
//! hash-consed DAG of `View` layers in a single request.
//!
//! A native tactic speaking the protocol keeps the answer it gets, so these
//! tests read the DAG as the host built it: what each node's head is
//! (fidelity against `View`), that one term is one node wherever it occurs
//! and two terms differing only in an implicit argument are two (sharing),
//! that children come before parents, that the depth and node budgets cut
//! rather than refuse, that a node's handle is good for a later request,
//! and that the whole read is one request. The interpreted path, a Heather
//! `Tac` asking `Snapshot`, is `lib/_tests/std/tactic/reflect_kit_tests.hthr`
//! and the end-to-end check at the bottom here.

use std::cell::RefCell;
use std::sync::OnceLock;

use heather_elab::host::{Answer, HeadView, NativeTactic, RExpr, Request, SnapHead, SnapView, Step};
use heather_elab::{ElabError, Elaborator, SemanticImage};

use crate::support;

const MODULES: &[(&str, &str)] = &[
    ("logic", include_str!("../../../lib/std/core/logic.hthr")),
    ("bool", include_str!("../../../lib/std/core/bool.hthr")),
    ("nat", include_str!("../../../lib/std/num/nat.hthr")),
    ("option", include_str!("../../../lib/std/core/option.hthr")),
    ("pair", include_str!("../../../lib/std/core/pair.hthr")),
    ("list", include_str!("../../../lib/std/data/list.hthr")),
    ("char", include_str!("../../../lib/std/text/char.hthr")),
    ("string", include_str!("../../../lib/std/text/string.hthr")),
    ("tactic", include_str!("../../../lib/std/tactic/tactic.hthr")),
];

static BASE: OnceLock<SemanticImage> = OnceLock::new();

fn elaborator() -> Elaborator {
    BASE.get_or_init(|| support::semantic_test_base(MODULES).semantic_image()).elaborator()
}

fn message(error: ElabError) -> String {
    match error {
        ElabError::Elab { msg, .. } => msg,
        other => other.to_string(),
    }
}

/// What the probe saw: the snapshot, how many requests it made, and the
/// head `View` gave a node's handle afterwards.
#[derive(Default)]
struct Seen {
    snap: Option<SnapView>,
    requests: usize,
    revisited: Option<HeadView>,
}

thread_local! {
    static SEEN: RefCell<Seen> = RefCell::new(Seen::default());
    static BUDGET: RefCell<(u64, u64)> = const { RefCell::new((64, 4096)) };
}

/// Snapshot the goal, `View` the target's first child by the handle the
/// snapshot gave it, and close the goal with the local named `h`, whose
/// type is the goal.
struct Probe {
    snap: Option<SnapView>,
    h: u64,
}

impl NativeTactic for Probe {
    fn start(&mut self) -> Result<Step, String> {
        let (depth, budget) = BUDGET.with(|b| *b.borrow());
        SEEN.with(|s| s.borrow_mut().requests += 1);
        Ok(Step::Ask(Request::Snapshot(Vec::new(), depth, budget)))
    }

    fn resume(&mut self, answer: Answer) -> Result<Step, String> {
        match answer {
            Answer::Snapshot(Ok(snap)) => {
                self.h = snap.locals.iter().find(|(l, _)| l.name == "h").map(|(l, _)| l.id).ok_or("no local `h`")?;
                let first = snap.nodes[snap.target].args.first().copied();
                SEEN.with(|s| s.borrow_mut().snap = Some(snap.clone()));
                self.snap = Some(snap.clone());
                match first {
                    Some(k) => {
                        SEEN.with(|s| s.borrow_mut().requests += 1);
                        Ok(Step::Ask(Request::View(snap.nodes[k].handle)))
                    }
                    None => Ok(Step::Done(RExpr::Local(self.h))),
                }
            }
            Answer::Head(v) => {
                SEEN.with(|s| s.borrow_mut().revisited = Some(v));
                Ok(Step::Done(RExpr::Local(self.h)))
            }
            Answer::Snapshot(Err(why)) => Ok(Step::Ask(Request::Fail(why, Vec::new()))),
            other => Err(format!("an answer to a request it did not make: {other:?}")),
        }
    }
}

fn probe() -> Box<dyn NativeTactic> {
    Box::new(Probe { snap: None, h: 0 })
}

/// The snapshot of `statement` taken under the locals `params` (which
/// must not name `h`), at the depth and budget given.
fn snapshot_at(params: &str, statement: &str, depth: u64, budget: u64) -> Seen {
    let mut e = elaborator();
    e.register_native_tactic("snap_probe", probe);
    SEEN.with(|s| *s.borrow_mut() = Seen::default());
    BUDGET.with(|b| *b.borrow_mut() = (depth, budget));
    let src = format!("import tactic;\nimport bool;\nimport nat;\nimport list;\ntheorem t({params}, h: {statement}): {statement} {{ by snap_probe }}");
    e.elab_source(&src).unwrap_or_else(|err| panic!("{}", err.render(&src)));
    SEEN.with(|s| std::mem::take(&mut *s.borrow_mut()))
}

fn snapshot(params: &str, statement: &str) -> SnapView {
    snapshot_at(params, statement, 64, 4096).snap.expect("the probe saw a snapshot")
}

fn local_id(snap: &SnapView, name: &str) -> u64 {
    snap.locals.iter().find(|(l, _)| l.name == name).map(|(l, _)| l.id).unwrap_or_else(|| panic!("no local `{name}`"))
}

/// Every child is numbered below its parent, and every number is a node.
fn assert_children_first(snap: &SnapView) {
    for (i, n) in snap.nodes.iter().enumerate() {
        for &k in n.args.iter().chain(&n.hidden) {
            assert!(k < i, "node {i}'s child {k} comes after it: {snap:#?}");
        }
    }
    assert!(snap.target < snap.nodes.len());
    for (_, n) in &snap.locals {
        assert!(*n < snap.nodes.len());
    }
}

/// Each node is `View`'s layer: an equation's two sides, a local applied
/// to its argument, `+` as the global applied to its written arguments, a
/// numeral, and the locals by their references.
#[test]
fn nodes_are_view_layers() {
    let snap = snapshot("f: Nat → Nat, x: Nat", "f(x + 1) = f(x + 1)");
    assert_children_first(&snap);
    let target = &snap.nodes[snap.target];
    assert_eq!(target.head, SnapHead::Eq, "{snap:#?}");
    let [l, r] = target.args[..] else { panic!("an equation has two sides: {snap:#?}") };
    let call = &snap.nodes[l];
    assert_eq!(call.head, SnapHead::Local(local_id(&snap, "f")), "{snap:#?}");
    let [sum] = call.args[..] else { panic!("`f` is applied to one argument: {snap:#?}") };
    let SnapHead::Global(_, name) = &snap.nodes[sum].head else { panic!("`x + 1` is a call: {snap:#?}") };
    assert!(name.contains("add") || name == "+", "{name}");
    let [x, one] = snap.nodes[sum].args[..] else { panic!("`+` has two written arguments: {snap:#?}") };
    assert_eq!(snap.nodes[x].head, SnapHead::Local(local_id(&snap, "x")));
    assert_eq!(snap.nodes[one].head, SnapHead::Lit(heather_kernel::term::Numeral::from_u64(1)));
    // The two sides are one term, so one node.
    assert_eq!(l, r, "{snap:#?}");
}

/// One term is one node wherever it is met: the goal and the local whose
/// type it is, and a subterm under both sides. The DAG holds each once.
#[test]
fn equal_terms_share_a_node() {
    let snap = snapshot("xs: List<Nat>, n: Nat", "xs.len() + n = n + xs.len()");
    assert_children_first(&snap);
    let h = snap.locals.iter().find(|(l, _)| l.name == "h").map(|(_, n)| *n).unwrap();
    assert_eq!(h, snap.target, "the local `h` has the goal as its type");
    let [l, r] = snap.nodes[snap.target].args[..] else { panic!("{snap:#?}") };
    assert_ne!(l, r);
    let [len_l, n_l] = snap.nodes[l].args[..] else { panic!("{snap:#?}") };
    let [n_r, len_r] = snap.nodes[r].args[..] else { panic!("{snap:#?}") };
    assert_eq!(len_l, len_r, "`xs.len()` is one node: {snap:#?}");
    assert_eq!(n_l, n_r, "`n` is one node: {snap:#?}");
    // No two nodes stand for the same term: every node is distinct by
    // head and children (the DAG is hash-consed).
    for (i, a) in snap.nodes.iter().enumerate() {
        for b in &snap.nodes[..i] {
            let same_shape = a.head == b.head && a.args == b.args && a.hidden == b.hidden;
            assert!(!same_shape || matches!(a.head, SnapHead::Opaque | SnapHead::Cut | SnapHead::Lam | SnapHead::Pi), "two nodes alike: {a:?} {b:?}");
        }
    }
}

/// A call's arguments `View` leaves out are its `hidden` children, so two
/// calls that differ only there are two nodes: `len` at `List<Nat>` and at
/// `List<Bool>` of the empty list.
#[test]
fn implicit_arguments_are_hidden_children() {
    let snap = snapshot("xs: List<Nat>", "xs.len() = xs.len()");
    assert_children_first(&snap);
    let [l, _] = snap.nodes[snap.target].args[..] else { panic!("{snap:#?}") };
    let len = &snap.nodes[l];
    assert!(matches!(&len.head, SnapHead::Global(_, name) if name.contains("len")), "{snap:#?}");
    assert_eq!(len.args.len(), 1, "one written argument: {snap:#?}");
    assert!(!len.hidden.is_empty(), "the element type is a hidden argument: {snap:#?}");
    assert!(len.hidden.iter().all(|k| !len.args.contains(k)));

    let snap = snapshot("u: Nat", "List::len(([] : List<Nat>)) = List::len(([] : List<Bool>))");
    let [l, r] = snap.nodes[snap.target].args[..] else { panic!("{snap:#?}") };
    assert_ne!(l, r, "the two lengths differ in their implicit argument: {snap:#?}");
    assert_ne!(snap.nodes[l].hidden, snap.nodes[r].hidden, "{snap:#?}");
}

/// A field read is `Field` with the record first, whether the record has a
/// projection definition or the read is left inline.
#[test]
fn field_reads_are_normalised() {
    let mut e = elaborator();
    e.register_native_tactic("snap_probe", probe);
    SEEN.with(|s| *s.borrow_mut() = Seen::default());
    BUDGET.with(|b| *b.borrow_mut() = (64, 4096));
    let src = "import tactic;\nimport nat;\nrecord Pt { px: Nat, py: Nat }\n\
               theorem t(p: Pt, h: p.px = p.py): p.px = p.py { by snap_probe }";
    e.elab_source(src).unwrap_or_else(|err| panic!("{}", err.render(src)));
    let snap = SEEN.with(|s| s.borrow_mut().snap.take()).unwrap();
    let [l, r] = snap.nodes[snap.target].args[..] else { panic!("{snap:#?}") };
    assert_eq!(snap.nodes[l].head, SnapHead::Field("px".into()), "{snap:#?}");
    assert_eq!(snap.nodes[r].head, SnapHead::Field("py".into()), "{snap:#?}");
    assert_eq!(snap.nodes[l].args.first(), snap.nodes[r].args.first(), "one record, one node: {snap:#?}");
    assert_eq!(snap.nodes[snap.nodes[l].args[0]].head, SnapHead::Local(local_id(&snap, "p")));
}

/// Past the depth or the node budget a node is `Cut`, not a refusal, and
/// its handle still answers `View`.
#[test]
fn budgets_cut_and_handles_stay_good() {
    let seen = snapshot_at("f: Nat → Nat, x: Nat", "f(x + 1) = f(x)", 0, 4096);
    let snap = seen.snap.unwrap();
    assert_eq!(snap.nodes[snap.target].head, SnapHead::Eq);
    for &k in &snap.nodes[snap.target].args {
        assert_eq!(snap.nodes[k].head, SnapHead::Cut, "depth 0 reads the roots only: {snap:#?}");
    }
    match seen.revisited {
        Some(HeadView::Local(..)) => {}
        other => panic!("a cut node's handle `View`s as the call it is: {other:?}"),
    }

    let snap = snapshot_at("f: Nat → Nat, x: Nat", "f(x + 1) = f(x)", 64, 1).snap.unwrap();
    let read = snap.nodes.iter().filter(|n| n.head != SnapHead::Cut).count();
    assert_eq!(read, 1, "a budget of one reads one node: {snap:#?}");
}

/// The whole goal is one request: the probe asks `Snapshot` and then the
/// one `View` it chooses to, and nothing else.
#[test]
fn one_request_reads_the_goal() {
    let seen = snapshot_at("xs: List<Nat>, f: Nat → Bool", "f(xs.len() + 2 * xs.len()) = f(0)", 64, 4096);
    assert_eq!(seen.requests, 2, "a snapshot and one revisit");
    let snap = seen.snap.unwrap();
    assert_children_first(&snap);
    // Deep enough to reach the numerals under both sides.
    assert!(snap.nodes.iter().any(|n| n.head == SnapHead::Lit(heather_kernel::term::Numeral::from_u64(2))), "{snap:#?}");
    assert!(snap.nodes.iter().any(|n| n.head == SnapHead::Lit(heather_kernel::term::Numeral::from_u64(0))), "{snap:#?}");
}

/// A Heather tactic asks the same request through `Tac` and gets the same
/// DAG as `SnapInfo`: a tactic that closes an equation whose two sides are
/// one node, and refuses one whose sides only compute to each other.
#[test]
fn interpreted_tactics_read_snapshots() {
    let tactic = "fn same_sides() → Tac<Expr> {
             goal_snapshot().or_fail(\"same_sides: \").bind(λ s => match s.nodes.nth(s.target) {
                 Some(n) => match n.head {
                     SEq => match n.args {
                         Cons(l, rest) => match rest {
                             Cons(r, _) => match l.same(r) {
                                 True => reflexivity(),
                                 False => fail(\"same_sides: two nodes\", []),
                             },
                             Nil => fail(\"same_sides: one side\", []),
                         },
                         Nil => fail(\"same_sides: no sides\", []),
                     },
                     _ => fail(\"same_sides: not an equation\", []),
                 },
                 None => fail(\"same_sides: no target\", []),
             })
         }";
    let src = format!("import tactic;\nimport nat;\nimport list;\nimport option;\n{tactic}\ntheorem t(f: Nat → Nat, x: Nat): f(x + 1) = f(x + 1) {{ by same_sides() }}");
    let mut e = elaborator();
    e.elab_source(&src).unwrap_or_else(|err| panic!("{}", err.render(&src)));
    let src = format!("import tactic;\nimport nat;\nimport list;\nimport option;\n{tactic}\ntheorem t(x: Nat): x + 0 = x {{ by same_sides() }}");
    let msg = match elaborator().elab_source(&src) {
        Err(err) => message(err),
        Ok(()) => panic!("`x + 0` and `x` are two nodes"),
    };
    assert!(msg.contains("same_sides: two nodes"), "{msg}");
}

/// A generator has no goal: `Snapshot` is refused there with the reason,
/// not answered.
#[test]
fn generators_have_no_snapshot() {
    let src = "import tactic;\nimport nat;\nimport list;\n
         fn snap_gen() → Tac<List<Decl>> {
             snapshot([], 4, 16).bind(λ c => match c {
                 Accepted(_) => fail(\"answered\", []),
                 Refused(why) => fail(\"refused: \" ++ why, []),
             })
         }
         generate snap_gen();";
    let msg = match elaborator().elab_source(src) {
        Err(err) => message(err),
        Ok(()) => panic!("the generator fails either way"),
    };
    assert!(msg.contains("refused: a generator has no goal to snapshot"), "{msg}");
}
