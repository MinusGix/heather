//! `read` turns an ordinary function into native code, for a goal `Native(f)`,
//! and its preconditions into code that tests them, for a goal `Guard(n)`.
//!
//! Every part of the source is read into code together with the proof that the
//! code computes that part. The two are only ever made by a theorem of
//! `lib/native/read.hthr` that joins readings of smaller parts, so there is no
//! code whose proof could be missing. What has no theorem is refused by name.
//!
//! A reading also has the value itself, put together again from the pieces that
//! were read. The steps mention those pieces, and only the whole is compared
//! with the source, once. docs/native/compiler-design.md, section 7, says more.
use super::*;
use crate::{blame::{Blamed, Form, Text}, ensure, solve::Node as N};
use heather_k1::{hash::{HashMap, HashSet}, nesting};
use std::{cell::RefCell, rc::Rc};

mod choice;
mod facts;
mod forms;
mod guard;
mod lanes;
mod native;
mod rule;
mod shared;
mod terms;
mod view;
use facts::{Asking, Facts};
use forms::{Reason, Rule, Same};
use terms::{Exp, Fun, Lent, Scope, Spot, Src, Terms, Ty, Width};
use view::{Callee, Cases, Run, View};

/// What a value is known by, whatever the context.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Key { Var(usize), Fun(Fun) }

impl Key {
    /// How much of the context it needs.
    fn level(self) -> usize { match self { Self::Var(i) => i + 1, Self::Fun(v) => v.level } }
}

/// What a value is found by. Two keys can differ, and still say that they are about the same value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Bare(Key);

/// A value that is in scope: as a term, and where each of its parts is.
#[derive(Clone, Debug)]
struct Held { term: Key, at: Vec<(usize, Ty)> }

/// Where a value goes when code is done with it.
#[derive(Clone)]
struct Dest {
    /// The ways out here, from the inside out.
    outs: Rc<Vec<Vec<Ty>>>,
    ways: Local,
    /// The function that says how a value leaves.
    out: Fun,
    to: To,
}

#[derive(Clone)]
enum To {
    /// To one label, with all its parts.
    Label(usize),
    /// To one label for each constructor.
    Each(Rc<Vec<usize>>),
    /// The value is a pass of a loop: around again, or out with a result.
    Turn { again: usize, state: Fun, done: Rc<Dest> },
    /// The value is `None` for an arm that stands in several places, and the code for that is behind
    /// a label. `Some(r)` is a result. The blocks that are used up on a way to the label are gone there.
    Or { other: usize, gone: Rc<RefCell<Vec<usize>>>, done: Rc<Dest> },
}

/// Code, the proof that it computes `value`, and what it leaves with.
#[derive(Clone, Copy)]
struct Read { code: Local, proof: Fun, value: Fun, left: Fun }

/// Where a value is, and which value.
type Place = ((usize, Ty), Key);
/// A type with several constructors: which one and its levels, what it is given,
/// and the constructors.
type Choices = (u32, u32, Vec<Local>, Vec<u32>);
/// One way to make such a value: the constructor, and what it hands over.
type Way = (Local, Vec<Local>, Vec<Ty>);

/// A step before the rest of the code.
enum Step {
    /// The reason is why the operation gives `value`. With an equation, it's about the
    /// other side of that.
    Set { op: Local, xs: Vec<Place>, value: Fun, why: (Reason, Option<Same>), before: Scope },
    Block { first: Read, us: Vec<Ty>, values: Fun, before: Scope },
}

/// How many values can be in scope, and how many can be read inside of each other.
/// The kernel couldn't check code that is near this.
const MOST: usize = 4000;
const TOO_LONG: &str = "with this, the code has more than 4,000 steps in a row. If something recurs on a constant here, have it recur on a word, and it becomes a loop";

/// What to take back when a scope ends.
enum Undo { Known(Bare, Option<Held>), Gone(usize) }

/// Something reads a block that the code before it has used up. Then the reader goes back to where that
/// was, and reads `by` first: an expression and its type. `from` is where the block is in `used`.
struct Wanted { block: Bare, by: Option<(Key, Fun)>, from: usize }
/// What has to be read first in an expression, for this block.
#[derive(Clone)]
struct Early { key: Key, ty: Fun, block: Bare }
const EARLIER: &str = "`read`: this has to be read earlier";

const GONE: &str = "this block was changed or handed on before, and here the one from before is used. It isn't there any more, and nothing says how to make it again";
const LENT: &str = "this block comes from outside of the loop, and each round would change it. Have the loop change it itself, as a `let mut` from before the loop";

/// Code that is being read from the start on.
struct Line { scope: Scope, steps: Vec<Step>, outs: Rc<Vec<Vec<Ty>>> }

/// How many steps it may take to compute a term with variables. See [Reader::near].
const NEAR: usize = 1 << 14;

struct Reader<'e, 'a, 'b> {
    t: Terms<'e, 'a, 'b>,
    /// The values in scope. `log` is what to take back when a scope ends.
    known: HashMap<Bare, Held>,
    log: Vec<Undo>,
    /// Where blocks were that the code has changed or handed on. See [Self::block_at].
    gone: HashSet<usize>,
    /// Whether a term needs one of its variables when it runs, as [Self::asks_for] says.
    asked: HashMap<(Local, u32, bool), bool>,
    /// Arms that stand in several places and can't be read behind a label.
    apart: HashSet<Local>,
    /// The same for all code that was read, also where the scope has ended.
    used: Vec<usize>,
    /// Whether blocks can be read at all. If not, nothing has to be in order. See [Self::in_order].
    blocks: bool,
    /// What reads a block that is gone, while the reader goes back to before that.
    wanted: Option<Wanted>,
    /// What to read first in an expression, and the blocks for which that didn't help.
    early: HashMap<Bare, Vec<Early>>,
    too_late: HashSet<Bare>,
    /// Whether a block is made again. Then what is gone isn't known.
    again: bool,
    /// How many places there were before the body of the loop that is being read.
    outside: usize,
    /// Which inputs each function that is called uses up, by its native code.
    uses: HashMap<u32, Rc<Vec<usize>>>,
    /// The same for the function that is being read, as far as it is known.
    own_uses: Rc<Vec<usize>>,
    /// What each place holds, up to the last one that was filled.
    placed: Vec<Key>,
    /// Rules by the function whose applications they read.
    rules: HashMap<u32, Vec<Rc<Rule>>>,
    /// The functions with native code, and the declaration that has it.
    natives: HashMap<u32, Vec<native::Registered>>,
    /// Whether this reading targets `NativeCodeOn` (allows `extern C fn` and `NativeOn` callees).
    foreign_mode: bool,
    /// The native functions and `extern C fn` axioms that were called.
    called: Vec<native::CalledEntry>,
    /// Synthesized `(routine, ForeignSpec)` pairs for `extern C fn` callees in this reading.
    foreign_specs: HashMap<u32, (Local, Local)>,
    /// Cache of whether a declaration transitively references an `extern C fn` axiom.
    extern_c_decls: HashMap<u32, bool>,
    /// Tests that are known to come out this way, with the proof.
    facts: Vec<(Fun, bool, Fun)>,
    /// Branch conditions known to be true/false inside the current branch arm, with their `Id(Bool, b, c)` proof.
    branch_facts: Vec<(Fun, bool, Fun)>,
    /// The instances that weren't there, for messages.
    missing: Vec<forms::Missing>,
    /// The same for what something else has read. See [Self::remark].
    passed: Vec<forms::Missing>,
    /// Cached instance and `Decide` searches over trimmed contexts, keyed by canonical `Fun`.
    instances: HashMap<Fun, std::result::Result<Local, forms::MissedWhy>>,
    decides: HashMap<Fun, Option<Local>>,
    /// The rules with instances that led to a refusal, and for which expression. And the last one that was chosen.
    barred: HashSet<(u32, Key)>,
    chosen: Option<(u32, Key)>,
    /// Whether this is a plain loop that a rule with instances puts into lanes. It has code without them too.
    for_speed: bool,
    /// The classes that a rule asked for in vain, for which expression, and whether that was for
    /// another form of it. See [Self::same_in_vain].
    in_vain: Vec<(Key, Vec<u32>, bool)>,
    /// Whether a hypothesis is being read, which may only take operations.
    asking: Asking,
    /// The function being read, if it calls itself.
    recursion: Option<native::Recursion>,
    /// How a choice of each type is held.
    choices_kept: HashMap<Local, Option<Rc<choice::Kept>>>,
    /// The functions that are done to all lanes at once, when they are asked for.
    lane_functions: Option<Rc<Vec<lanes::Done>>>,
    /// For messages: the function that `read` was called for, and what is read.
    root: Option<u32>,
    spot: Option<Rc<Spot>>,
    /// How many values are being read, each for the one before it.
    deep: usize,
    boolean: u32,
    list: u32,
    option: u32,
    word: u32,
    lanes: u32,
    to_nat: u32,
    /// The types of what a program is lent, where they are in scope.
    lent: [(Option<u32>, Lent); 5],
    /// The type of the memory that Linux has given to the program.
    space: Option<u32>,
    /// The type inside of them.
    thing: Option<u32>,
    /// Pattern B file channel types (`std::world::channel::{FilePool, FileChannel}`).
    file_pool: Option<u32>,
    file_channel: Option<u32>,
    /// `false_elim`, which is a theorem and so has no definition to open.
    no_case: u32,
}

impl Elab<'_, '_> {
    pub(super) fn read(&mut self, args: &[Node<Arg>], goal: Local, d: usize) -> Result<Local> {
        let odd = || err("`read` takes no arguments, or the number of a precondition that has to be tested and the names of all parameters");
        let (wanted, names) = match args {
            [] => (None, vec![]),
            [one, names @ ..] if let X::Nat(n) = self.ast[one.kind.value].kind => (self.ast[n].parse().ok(), names.iter().map(|name| match &self.ast[name.kind.value].kind {
                X::Path(path) if let [name] = path.as_slice() => Ok(self.ast[name.kind].to_owned()),
                _ => Err(odd()),
            }).collect::<Result<_>>()?),
            _ => return Err(odd()),
        };
        self.resolve()?;
        self.a.fuel = crate::CERTIFICATE_GAS;
        // A `main` is read with all that it calls, in one piece. `cat` takes 10 million steps.
        self.a.levels.raise(2 * crate::GAS as usize);
        let goal = self.a.zonk(goal)?;
        let (native, native_on, guard, guard_on, args) = {
            let mut t = Terms::new(self, d)?;
            let goal = t.whnf(goal)?;
            let (head, args) = t.el.a.head_args(goal);
            let is = |id: Option<u32>| matches!(head, N::Global(g, _) if Some(g) == id);
            (is(Some(t.id("NativeCode"))), is(Some(t.id("NativeCodeOn"))), is(t.optional("GuardCode")), is(t.optional("GuardCodeOn")), args)
        };
        ensure(native || native_on || guard || guard_on, "`read` proves `Native(f)` for a function `f`, or `NativeOn(f)` / `Guard(n)` / `GuardOn(n)`")?;
        ensure(args.iter().all(|&x| self.a.is_closed(x)), "`read` needs a function that doesn't depend on anything local")?;
        if guard || guard_on { return self.guard([args[0], args[1], args[2]], guard_on, wanted, &names, d) }
        ensure(wanted.is_none(), "`read` takes the number of a precondition only for `Guard(n)`")?;
        self.reading(d, native_on, |reader| {
            let (a, f) = (reader.t.copy(args[0])?, reader.t.copy(args[1])?);
            reader.native(a, f)
        })
    }

    /// Read something, with what its calls need in the context. That has to be
    /// known before anything is read. And so has what it does to its own blocks, if it calls itself.
    fn reading<T>(&mut self, d: usize, foreign_mode: bool, run: impl Fn(&mut Reader) -> Result<T>) -> Result<T> {
        let (mut called, mut uses): (_, Rc<Vec<usize>>) = (vec![], Rc::default());
        loop {
            let mut reader = Reader::new(self, d, foreign_mode)?;
            reader.called.clone_from(&called);
            reader.own_uses.clone_from(&uses);
            let out = run(&mut reader)?;
            if reader.called == called && reader.own_uses == uses { reader.remark(); return Ok(out) }
            (called, uses) = (reader.called, reader.own_uses);
        }
    }
}

impl<'e, 'a, 'b> Reader<'e, 'a, 'b> {
    fn new(el: &'e mut Elab<'a, 'b>, d: usize, foreign_mode: bool) -> Result<Self> {
        let mut t = Terms::new(el, d)?;
        let (boolean, list, option, word, to_nat) = (t.known("Bool")?, t.known("List")?, t.known("Option")?, t.known("BitVec")?, t.known("BitVec::to_nat")?);
        let (no_case, lanes) = (t.known("false_elim")?, t.id("Lanes"));
        let lent = [("std::world::output", "Output", Lent::Output), ("std::world::output", "Errors", Lent::Errors), ("std::world::input", "StandardInput", Lent::Input), ("native::lent", "Native::Unread", Lent::Input),
            ("std::world::disk", "LinuxDisk", Lent::Disk)]
            .map(|(home, name, k)| (t.el.module.library(home, name), k));
        let (thing, space) = (t.el.module.library("std::world::thing", "Thing"), t.el.module.library("std::memory::space", "Space"));
        let (file_pool, file_channel) = (t.el.module.library("std::world::channel", "FilePool"), t.el.module.library("std::world::channel", "FileChannel"));
        let mut reader = Self { t, known: HashMap::default(), log: vec![], gone: HashSet::default(), asked: HashMap::default(), apart: HashSet::default(), used: vec![], blocks: false, wanted: None, early: HashMap::default(), too_late: HashSet::default(), again: false, outside: 0, uses: HashMap::default(), own_uses: Rc::default(), placed: vec![], rules: HashMap::default(), natives: HashMap::default(),
            foreign_mode, called: vec![], foreign_specs: HashMap::default(), extern_c_decls: HashMap::default(), facts: vec![], branch_facts: vec![], missing: vec![], passed: vec![], instances: HashMap::default(), decides: HashMap::default(), barred: HashSet::default(), chosen: None, for_speed: false, in_vain: vec![], asking: Asking::No, recursion: None, choices_kept: HashMap::default(), lane_functions: None, root: None, spot: None, deep: 0, boolean, list, option, word, lanes, to_nat, lent, space, thing, file_pool, file_channel, no_case };
        reader.load()?;
        reader.blocks = reader.t.el.module.known("native::slots::Native::Form::new_block").is_some()
            || reader.t.el.module.known("native::channels::Native::Form::ch_new_block_nat").is_some();
        Ok(reader)
    }

    /// What is read now, for messages. A term that the reader made is part of
    /// the expression that it made it for.
    fn read_at(&mut self, e: &Src) {
        // Back in a function that something else was used by: go on from there.
        let mut up = self.spot.clone();
        if let Some(of) = &e.of {
            for _ in 0..64 {
                let Some(spot) = up.clone() else { break };
                up = match &spot.of { Some(at) if Rc::ptr_eq(at, of) => break, Some(at) => at.by.clone(), None => spot.up.clone() };
            }
        }
        self.spot = Some(Rc::new(Spot { of: e.of.clone(), at: e.x, env: e.env.clone(), up }));
    }

    /// Read `e`, and then go on with what was read before. After a refusal the
    /// spot stays where it is.
    fn reading<T>(&mut self, e: &Src, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let before = self.spot.clone();
        self.read_at(e);
        if self.deep == MOST.min(nesting::limit()) { let x = self.t.term(e)?; return self.refuse(x, TOO_LONG) }
        self.deep += 1;
        let out = f(self)?;
        self.deep -= 1;
        self.spot = before;
        Ok(out)
    }

    fn refuse<T>(&mut self, x: Local, why: &str) -> Result<T> {
        // What a hypothesis says can be about numbers that no register holds. Then it isn't said, and
        // nobody asks why. To write that out takes long, since it can be about a whole computation.
        if self.asking != facts::Asking::No {
            *self.t.el.module.blamed.borrow_mut() = Some(Blamed { message: why.into(), within: vec![], made: vec![] });
            return Err(err(why))
        }
        // The types of a generic function that stands alone would be printed as open.
        let about = if let N::Global(id, _) = self.t.el.a.get(x) { self.t.el.module.global_name(id) } else { self.t.show(x) };
        let mut out = format!("`read` can't make code for `{about}`: {why}");
        // Every function on the way, with what is at fault in it, and around that.
        let (mut within, mut made, mut memo, mut scope): (Vec<(u32, Vec<Form>)>, _, _, _) = (vec![], vec![], HashMap::default(), 0);
        let (mut spot, mut last): (_, terms::Of) = (self.spot.clone(), None);
        let mut help = None;
        made.push(self.plain_text(x));
        while let Some(now) = spot.or_else(|| last.take().and_then(|of| of.by.clone())) {
            scope += 1;
            help = help.or_else(|| self.would_help(&now));
            match &now.of {
                None => if made.len() < 100 { made.push(self.plain_text(now.at)) },
                Some(of) => {
                    if last.as_ref().is_none_or(|last| !Rc::ptr_eq(last, of)) { within.push((of.id, vec![])); }
                    last = Some(of.clone());
                    let form = self.t.el.a.form(now.at, 0, (scope, &self.t.outside(&now.env)), &mut memo);
                    within.last_mut().unwrap().1.push(form);
                }
            }
            spot = now.up.clone();
        }
        // An instance that a test needed isn't something that anyone wrote there.
        let instance = |id: u32| self.t.el.module.instances.ids().any(|x| x == id);
        let names: Vec<_> = within.iter().enumerate().filter(|&(i, x)| i == 0 || !instance(x.0)).map(|x| x.1).filter_map(|(id, _)| self.t.el.module.display_name(*id)).take(8).collect();
        if !names.is_empty() { out.push_str(&format!(" (in `{}`)", names.join("`, used by `"))); }
        if let Some(help) = help { out.push_str(&format!(". {help}")); }
        if within.is_empty() && let Some(id) = self.root { within.push((id, vec![])); }
        *self.t.el.module.blamed.borrow_mut() = Some(Blamed { message: out.clone(), within, made });
        Err(err(out))
    }

    fn plain_text(&mut self, x: Local) -> Text {
        let x = self.t.written(x, &mut HashMap::default()).unwrap_or(x);
        let level = self.t.level();
        self.t.el.module.plain_text(self.t.el.a, self.t.el.ast, x, level)
    }

    // Types.

    /// The machine's type for a source type, if it is one value.
    fn machine(&mut self, ty: Local) -> Result<Option<Ty>> {
        let ty = self.t.whnf(ty)?;
        let (head, args) = self.t.el.a.head_args(ty);
        let N::Global(id, _) = head else { return Ok(None) };
        Ok(if id == self.boolean { Some(Ty::Bit) }
        else if id == self.word { self.width(args[0])?.map(Ty::Word) }
        else if id == self.list {
            match self.machine(args[0])? {
                Some(Ty::Word(w)) => Some(Ty::Buffer(w)),
                // Places, each with a word or `(u64, FileChannel)` or nothing in it yet.
                None => match self.places(ty)? {
                    Some(item) => match self.machine(item)? {
                        Some(Ty::Word(w)) => Some(Ty::Block(w)),
                        None => {
                            let item = self.t.whnf(item)?;
                            let (ihead, iargs) = self.t.el.a.head_args(item);
                            if matches!(ihead, N::Global(pid, _) if pid == self.t.id("Pair"))
                                && iargs.len() == 2
                                && self.machine(iargs[0])? == Some(Ty::Word(Width::W64))
                                && self.machine(iargs[1])? == Some(Ty::Channel)
                            {
                                Some(Ty::ChBlock)
                            } else {
                                None
                            }
                        }
                        _ => None,
                    },
                    None => None,
                },
                _ => None,
            }
        } else if id == self.lanes {
            // They fill one vector register or more.
            match (self.machine(args[0])?, self.literal(args[1])?) {
                (Some(Ty::Word(w)), Some(n)) if n > 0 && n % (128 / w.bits()) == 0 => Some(Ty::Lanes(n, w)),
                (Some(Ty::Bit), Some(n)) if n > 0 => Some(Ty::Answers(n)),
                _ => None,
            }
        } else if self.space == Some(id) { Some(Ty::Thing(Lent::Memory)) }
        else if self.file_pool == Some(id) { Some(Ty::DiskPool) }
        else if self.file_channel == Some(id) { Some(Ty::Channel) }
        else { None })
    }

    /// What the places of a block can hold, for a list of `Option`.
    fn places(&mut self, ty: Local) -> Result<Option<Local>> {
        let mut ty = ty;
        for outer in [self.list, self.option] {
            let whole = self.t.whnf(ty)?;
            let (head, args) = self.t.el.a.head_args(whole);
            if !matches!(head, N::Global(id, _) if id == outer) { return Ok(None) }
            ty = args[0];
        }
        Ok(Some(ty))
    }

    /// Whether `item` is a 1-computational-field `eta` struct (not itself a primitive machine or
    /// lent type) whose sole runtime part is a single `Ty::Word(w)`, returning `(w, λ v: item => proj(v))`.
    pub(super) fn word_struct(&mut self, item: Local) -> Result<Option<(Width, Local)>> {
        if !self.blocks { return Ok(None) }
        let item = self.t.whnf(item)?;
        if self.machine(item)?.is_some() || self.lent(item)?.is_some() || self.choices(item)?.is_some() {
            return Ok(None)
        }
        let dummy = self.t.put(N::Triv(0))?;
        if self.fields(item, dummy)?.is_none() || self.lost(item)?.is_some() {
            return Ok(None)
        }
        self.t.ctx.push(item);
        let v = self.t.var(0)?;
        let item_s = self.t.shift(item, 1)?;
        let parts = self.parts(item_s, v)?;
        if let [(proj_body, Ty::Word(w))] = parts.as_slice() {
            let proj = self.t.leave(*proj_body)?;
            Ok(Some((*w, proj)))
        } else {
            self.t.ctx.pop();
            Ok(None)
        }
    }

    /// Whether `ty` is `List<Option<item>>` where `item` is a 1-word `eta` struct.
    pub(super) fn word_block_item(&mut self, ty: Local) -> Result<Option<(Local, Width, Local)>> {
        if !self.blocks || self.t.optional("unwrap_block").is_none() { return Ok(None) }
        let Some(item) = self.places(ty)? else { return Ok(None) };
        let Some((w, proj)) = self.word_struct(item)? else { return Ok(None) };
        Ok(Some((item, w, proj)))
    }

    /// Whether `item` is an `eta` struct whose runtime parts are exactly `(Ty::Word(W64), Ty::Channel)`
    /// (such as `ReadFile` / `WriteFile`), returning `(λ v: item => proj_w(v), λ v: item => proj_ch(v))`.
    pub(super) fn ch_struct(&mut self, item: Local) -> Result<Option<(Local, Local)>> {
        if !self.blocks { return Ok(None) }
        let item = self.t.whnf(item)?;
        if self.machine(item)?.is_some() || self.lent(item)?.is_some() || self.choices(item)?.is_some() {
            return Ok(None)
        }
        // Exclude raw `Pair<u64, FileChannel>` which is already handled directly as `Ty::ChBlock`.
        if matches!(self.t.el.a.head_args(item), (N::Global(pid, _), _) if pid == self.t.id("Pair")) {
            return Ok(None)
        }
        let dummy = self.t.put(N::Triv(0))?;
        if self.fields(item, dummy)?.is_none() || self.lost(item)?.is_some() {
            return Ok(None)
        }
        self.t.ctx.push(item);
        let v = self.t.var(0)?;
        let item_s = self.t.shift(item, 1)?;
        let parts = self.parts(item_s, v)?;
        self.t.ctx.pop();
        if let [(proj_w_body, Ty::Word(Width::W64)), (proj_ch_body, Ty::Channel)] = parts.as_slice() {
            let proj_w = self.t.lam(item, *proj_w_body)?;
            let proj_ch = self.t.lam(item, *proj_ch_body)?;
            Ok(Some((proj_w, proj_ch)))
        } else {
            Ok(None)
        }
    }

    /// Whether `ty` is `List<Option<item>>` where `item` is a `(u64, FileChannel)` `eta` struct.
    pub(super) fn ch_block_item(&mut self, ty: Local) -> Result<Option<(Local, Local, Local)>> {
        if !self.blocks || self.t.optional("unwrap_ch_block").is_none() { return Ok(None) }
        let Some(item) = self.places(ty)? else { return Ok(None) };
        let Some((proj_w, proj_ch)) = self.ch_struct(item)? else { return Ok(None) };
        Ok(Some((item, proj_w, proj_ch)))
    }

    fn width(&mut self, n: Local) -> Result<Option<Width>> {
        let n = self.t.whnf(n)?;
        let n = self.literal(n)?;
        Ok(Width::ALL.into_iter().find(|w| n == Some(w.bits())))
    }

    /// The number that a term computes to, if it is a small one.
    fn literal(&mut self, n: Local) -> Result<Option<u64>> {
        // The length of a table can take millions of steps. The kernel is fast, and it
        // works out both sides of a product before it gives an answer.
        if matches!(self.t.el.a.get(n), N::App(..) | N::Global(..) | N::Succ(..)) && self.t.el.a.is_closed(n)
            && let Some(times) = self.t.el.state().omega.as_ref().map(|laws| laws.mul)
        {
            let (times, one) = (self.t.global_id(times)?, self.t.put(N::Lit(1))?);
            let product = self.t.apply(times, &[n, one])?;
            if let Some(k) = self.t.el.a.ask_head(self.t.el.module, product)? && let N::Lit(k) = self.t.el.a.get(k) { return Ok(Some(k)) }
        }
        Ok(self.near(n, Self::computed)?.flatten())
    }

    /// What a term computes to, or itself if that isn't near by.
    fn opened(&mut self, x: Local) -> Result<Local> { Ok(self.near(x, |me, x| me.t.whnf(x))?.unwrap_or(x)) }

    /// Compute a term. With variables in it, it can be what a loop gives, and nobody wants to run that
    /// here. So then it may only take a few steps.
    fn near<T>(&mut self, x: Local, compute: impl FnOnce(&mut Self, Local) -> Result<T>) -> Result<Option<T>> {
        if self.t.el.a.is_closed(x) { return compute(self, x).map(Some) }
        let rest = self.t.el.a.allot(NEAR);
        let found = compute(self, x);
        self.t.el.a.give_back(rest);
        match found { Err(e) if e.message == "fuel" && rest > 0 => Ok(None), found => found.map(Some) }
    }

    fn computed(&mut self, n: Local) -> Result<Option<u64>> {
        let (mut n, mut more) = (self.t.whnf(n)?, 0);
        loop {
            match self.t.el.a.get(n) {
                N::Zero => return Ok(Some(more)),
                N::Lit(k) => return Ok(k.checked_add(more)),
                N::Succ(m) if more < 4096 => { more += 1; n = self.t.whnf(m)?; }
                _ => return Ok(None),
            }
        }
    }

    /// The fields of a struct type: how to take each out, and its type.
    fn fields(&mut self, ty: Local, x: Local) -> Result<Option<Vec<(Local, Local)>>> {
        let ty = self.t.whnf(ty)?;
        if let N::Sigma(a, b) = self.t.el.a.get(ty) {
            let (fst, snd) = (self.t.put(N::Fst(x))?, self.t.put(N::Snd(x))?);
            let b = self.t.sub(b, fst)?;
            return Ok(Some(vec![(fst, a), (snd, b)]))
        }
        let (N::Global(id, ls), args) = self.t.el.a.head_args(ty) else { return Ok(None) };
        let Some(family) = self.t.el.module.families.get(&id).filter(|f| f.eta) else { return Ok(None) };
        let count = family.projections.len();
        let mut out = vec![];
        for i in 0..count as u32 {
            let proj = self.t.put(N::Global(id + 2 + i, ls))?;
            let mut inputs = args.clone();
            inputs.push(x);
            let part = self.t.apply(proj, &inputs)?;
            let ty = self.t.el.a.fields(self.t.el.module, id + 2 + i, ls, &inputs)?;
            out.push((part, self.t.copy(ty)?));
        }
        Ok(Some(out))
    }

    /// Which thing a value of this type is, if it is what a program is lent.
    fn lent(&mut self, ty: Local) -> Result<Option<Ty>> {
        let ty = self.t.whnf(ty)?;
        let N::Global(id, _) = self.t.el.a.get(ty) else { return Ok(None) };
        Ok(self.lent.iter().find(|l| l.0 == Some(id)).map(|l| Ty::Thing(l.1)))
    }

    /// Whether this is the type of all of these things. It doesn't say which one it is.
    fn is_thing(&mut self, ty: Local) -> Result<bool> {
        let ty = self.t.whnf(ty)?;
        Ok(matches!(self.t.el.a.get(ty), N::Global(id, _) if self.thing == Some(id)))
    }

    /// The parts of a value that are there at run time.
    fn parts(&mut self, ty: Local, x: Local) -> Result<Vec<(Local, Ty)>> {
        if let Some(t) = self.machine(ty)? { return Ok(vec![(x, t)]) }
        if let Some((item, w, proj)) = self.word_block_item(ty)? {
            let width = self.t.width(w)?;
            let unwrapped = self.t.call("unwrap_block", &[item, width, proj, x])?;
            return Ok(vec![(unwrapped, Ty::Block(w))])
        }
        if let Some((item, proj_w, proj_ch)) = self.ch_block_item(ty)? {
            let unwrapped = self.t.call("unwrap_ch_block", &[item, proj_w, proj_ch, x])?;
            return Ok(vec![(unwrapped, Ty::ChBlock)])
        }
        if let Some(kept) = self.kept(ty)? { return self.kept_parts(&kept, x) }
        let mut out = vec![];
        // The thing comes first, and its type doesn't say which one it is.
        let mut lent = self.lent(ty)?;
        for (x, ty) in self.fields(ty, x)?.unwrap_or_default() {
            match lent.take() { Some(t) => out.push((x, t)), None => out.extend(self.parts(ty, x)?) }
        }
        Ok(out)
    }

    fn parts_types(&mut self, ty: Local) -> Result<Vec<Ty>> {
        // No part's machine type depends on the value.
        let x = self.t.put(N::Triv(0))?;
        Ok(self.parts(ty, x)?.into_iter().map(|p| p.1).collect())
    }

    /// The first part of a type that no register or buffer holds, though it may
    /// say something at run time. Proofs and types say nothing then.
    fn lost(&mut self, ty: Local) -> Result<Option<Local>> { self.speaks(ty, true) }

    /// The first part of a type that may say something at run time. With `held`,
    /// parts that a register or buffer holds don't count.
    fn speaks(&mut self, ty: Local, held: bool) -> Result<Option<Local>> {
        if self.machine(ty)?.is_some() || self.lent(ty)?.is_some() || self.word_block_item(ty)?.is_some() || self.ch_block_item(ty)?.is_some() {
            return Ok(if held { None } else { Some(ty) })
        }
        // An order between words or other numbers comes down to one of `Nat`.
        let orders: Vec<u32> = self.t.el.orders();
        let ty = self.t.el.a.expose(self.t.el.module, ty, &|id| orders.contains(&id), self.t.d)?;
        if let N::Global(id, _) = self.t.el.a.head_of(ty) && orders.contains(&id) { return Ok(None) }
        let ty = self.t.whnf(ty)?;
        if let N::Global(id, _) = self.t.el.a.head_of(ty) && (id == self.word || id == self.list) { return Ok(Some(ty)) }
        match self.t.el.a.get(ty) {
            N::Sort(_) | N::Unit(_) | N::Empty(_) | N::SEmpty(_) | N::Id(..) | N::SEq(..) | N::Squash(_) => return Ok(None),
            N::Pi(a, b) => {
                // No register holds a function, whatever it gives.
                self.t.ctx.push(a);
                let says = self.speaks(b, false)?;
                self.t.ctx.pop();
                return Ok(says.map(|_| ty))
            }
            _ => {}
        }
        if held && self.kept(ty)?.is_some() {
            let level = self.t.level();
            for (_, domains, _) in self.choice(ty)?.unwrap().1 {
                for a in domains {
                    if let Some(part) = self.speaks(a, held)? { self.t.ctx.truncate(level); return Ok(Some(part)) }
                    self.t.ctx.push(a);
                }
                self.t.ctx.truncate(level);
            }
            return Ok(None)
        }
        // A type that a match gives, as `Bool::IsTrue(b)` does, says nothing if none of its arms does.
        if let (N::Rec(id, _), args) = self.t.el.a.head_args(ty) && let Some(&family) = self.t.el.module.recursors.get(&id) {
            let params = self.t.el.module.modes.get(&family).map_or(0, Vec::len);
            let shape = &self.t.el.module.families[&family];
            let inputs: Vec<_> = (0..shape.constructor_count()).map(|k| shape.inputs_of(k)).collect();
            if args.len() != params + 1 + inputs.len() + shape.indices + 1 { return Ok(Some(ty)) }
            let level = self.t.level();
            for (k, count) in inputs.into_iter().enumerate() {
                let mut arm = args[params + 1 + k];
                for _ in 0..count {
                    let N::Lam(a, body) = self.t.el.a.get(arm) else { self.t.ctx.truncate(level); return Ok(Some(ty)) };
                    self.t.ctx.push(a);
                    arm = body;
                }
                let says = self.speaks(arm, held)?;
                self.t.ctx.truncate(level);
                if says.is_some() { return Ok(Some(ty)) }
            }
            return Ok(None)
        }
        // No field's type matters by its value.
        let x = self.t.put(N::Triv(0))?;
        let Some(fields) = self.fields(ty, x)? else { return Ok(Some(ty)) };
        for (_, ty) in fields { if let Some(part) = self.speaks(ty, held)? { return Ok(Some(part)) } }
        Ok(None)
    }

    /// Constructors of a type with several of them, or with none.
    fn choices(&mut self, ty: Local) -> Result<Option<Choices>> {
        let ty = self.t.whnf(ty)?;
        let (N::Global(id, ls), args) = self.t.el.a.head_args(ty) else { return Ok(None) };
        if id == self.boolean || id == self.list || id == self.word { return Ok(None) }
        let Some(family) = self.t.el.module.families.get(&id) else { return Ok(None) };
        if family.eta || family.indices != 0 { return Ok(None) }
        let Some(ctors) = family.plain_constructors() else { return Ok(None) };
        Ok(Some((id, ls, args, ctors)))
    }

    /// `out` for a value that leaves as one tuple.
    fn put_all(&mut self, ty: Local) -> Result<(Vec<Ty>, Local)> {
        self.t.ctx.push(ty);
        let x = self.t.var(0)?;
        let inner = self.t.shift(ty, 1)?;
        let parts = self.parts(inner, x)?;
        let (xs, us): (Vec<_>, Vec<_>) = parts.into_iter().unzip();
        let body = self.t.tuple(&us, &xs)?;
        self.t.ctx.pop();
        Ok((us, self.t.lam(ty, body)?))
    }

    // Values in scope.

    fn key(&mut self, x: Local) -> Result<Key> {
        if let N::Var(i) = self.t.el.a.get(x) { return Ok(Key::Var(self.t.level() - 1 - i as usize)) }
        // The parameters of a field's type can have names of their own.
        let x = if self.is_path(x) { self.t.written(x, &mut HashMap::default())? } else { x };
        Ok(Key::Fun(self.t.name(x)?))
    }

    fn held(&mut self, key: Key) -> Result<Local> {
        match key {
            Key::Var(i) => self.t.var(self.t.level() - 1 - i),
            Key::Fun(v) => {
                // Fields of a variable are written out, so that a field of one
                // of them has one spelling, however it was reached. So is
                // whatever is small, since each function that is applied to the
                // context makes everything around it nest deeper. A function
                // keeps its name: calls of the one being read are found by it.
                let mut body = v.f;
                for _ in 0..v.level { let N::Lam(_, b) = self.t.el.a.get(body) else { return self.t.at(v) }; body = b; }
                let plain = self.is_path(body) || self.t.is_small(body) && !matches!(self.t.el.a.get(body), N::Lam(..));
                if !plain { return self.t.at(v) }
                self.t.term(&Src { x: body, env: None, level: v.level, of: None })
            }
        }
    }

    /// Whether `x` is a variable or a field of a field … of one.
    fn is_path(&self, mut x: Local) -> bool {
        let unwrap_id = self.t.el.module.known("native::slots::Native::unwrap_block");
        let unwrap_ch_id = self.t.el.module.known("native::channels::Native::unwrap_ch_block");
        loop {
            x = match self.t.el.a.get(x) {
                N::Var(_) => return true,
                N::Fst(y) | N::Snd(y) => y,
                N::App(_, y) => {
                    let (N::Global(id, _), args) = self.t.el.a.head_args(x) else { return false };
                    if (Some(id) == unwrap_id || Some(id) == unwrap_ch_id) && args.len() == 4 {
                        args[3]
                    } else {
                        let Some(&(of, _)) = self.t.el.module.observations.get(&id) else { return false };
                        if args.len() != self.t.el.module.modes.get(&of).map_or(0, Vec::len) + 1 { return false }
                        y
                    }
                }
                _ => return false,
            };
        }
    }

    /// Note where `x` is, and each part of it that has parts at run time.
    fn hold(&mut self, x: Local, ty: Local, at: &[(usize, Ty)]) -> Result<Held> {
        let key = self.key(x)?;
        let held = Held { term: key, at: at.to_vec() };
        self.note(key, held.clone());
        if let Some((item, w, proj)) = self.word_block_item(ty)? {
            let x_held = self.held(key)?;
            let width = self.t.width(w)?;
            let unwrapped = self.t.call("unwrap_block", &[item, width, proj, x_held])?;
            let ukey = self.key(unwrapped)?;
            self.note(ukey, Held { term: ukey, at: at.to_vec() });
            return Ok(held);
        }
        if let Some((item, proj_w, proj_ch)) = self.ch_block_item(ty)? {
            let x_held = self.held(key)?;
            let unwrapped = self.t.call("unwrap_ch_block", &[item, proj_w, proj_ch, x_held])?;
            let ukey = self.key(unwrapped)?;
            self.note(ukey, Held { term: ukey, at: at.to_vec() });
            return Ok(held);
        }
        if self.machine(ty)?.is_none() {
            // Its fields are looked up as fields of what it is held as.
            let x = self.held(key)?;
            let mut from = 0;
            let mut lent = self.lent(ty)?;
            for (x, ty) in self.fields(ty, x)?.unwrap_or_default() {
                // The type of the thing itself says nothing.
                let count = if lent.take().is_some() { let key = self.key(x)?; self.note(key, Held { term: key, at: vec![at[0]] }); 1 } else {
                    let count = self.parts(ty, x)?.len();
                    if count > 0 { self.hold(x, ty, &at[from..from + count])?; }
                    count
                };
                from += count;
            }
        }
        Ok(held)
    }

    fn look(&mut self, x: Local) -> Result<Option<Held>> {
        let key = self.key(x)?;
        Ok(self.at_hand(&key))
    }

    fn bare(&mut self, key: Key) -> Bare {
        // Without room for another term, nothing after this has it either.
        Bare(match key { Key::Var(_) => key, Key::Fun(v) => Key::Fun(Fun { f: self.t.bare(v.f).unwrap_or(v.f), ..v }) })
    }

    /// Where the value with this name is. A block in it can be gone, and [Self::block_at] says what follows.
    fn at_hand(&mut self, key: &Key) -> Option<Held> {
        let bare = self.bare(*key);
        self.known.get(&bare).filter(|held| !self.again || !held.at.iter().any(|at| self.gone.contains(&at.0))).cloned()
    }

    fn forget(&mut self, mark: usize) {
        while self.log.len() > mark {
            match self.log.pop().unwrap() {
                Undo::Known(key, Some(held)) => { self.known.insert(key, held); }
                Undo::Known(key, None) => { self.known.remove(&key); }
                Undo::Gone(at) => { self.gone.remove(&at); }
            }
        }
    }

    // Single values.

    /// Have the code compute a value, and say where its parts are.
    fn value(&mut self, e: &Exp, ty: Local, line: &mut Line) -> Result<Held> { self.reading(&e.head, |me| me.value_now(e, ty, line)) }

    fn value_now(&mut self, e: &Exp, ty: Local, line: &mut Line) -> Result<Held> {
        if let Some(held) = self.constant(e, ty, line)? { return Ok(held) }
        // A `let` leaves its value written out at every use. Remember it as it
        // was written, to recognise it there without reading it again.
        let x = self.t.whole(e)?;
        let key = self.key(x)?;
        if let Some(held) = self.at_hand(&key) { return Ok(held) }
        if let Some((item, w, proj)) = self.word_block_item(ty)? {
            let width = self.t.width(w)?;
            let unwrapped = self.t.call("unwrap_block", &[item, width, proj, x])?;
            let block_ty = self.t.val(Ty::Block(w))?;
            let held = self.value(&self.t.exp(unwrapped), block_ty, line)?;
            let out = self.hold(x, ty, &held.at)?;
            self.note(key, out.clone());
            return Ok(out);
        }
        if let Some((item, proj_w, proj_ch)) = self.ch_block_item(ty)? {
            let unwrapped = self.t.call("unwrap_ch_block", &[item, proj_w, proj_ch, x])?;
            let block_ty = self.t.val(Ty::ChBlock)?;
            let held = self.value(&self.t.exp(unwrapped), block_ty, line)?;
            let out = self.hold(x, ty, &held.at)?;
            self.note(key, out.clone());
            return Ok(out);
        }
        let held = self.in_order(key, ty, line, |me, line| {
            let view = me.view(e.clone(), line)?;
            me.value_of(view, ty, line)
        })?;
        self.note(key, held.clone());
        Ok(held)
    }

    fn note(&mut self, key: Key, held: Held) {
        let bare = self.bare(key);
        let old = self.known.insert(bare, held);
        self.log.push(Undo::Known(bare, old));
    }

    // Blocks.

    /// Why there is no form for this block. Those that there are have a module of their own.
    pub(super) fn no_block(&self, why: &'static str) -> &'static str {
        if self.t.el.module.known("native::slots::Native::Form::new_block").is_some() { why } else { "this is a block of memory. The operations on one come with `import native::slots;`" }
    }

    /// The block at this place, for an operation that reads it or, with `for_good`, for something that
    /// changes it or hands it on.
    ///
    /// Equal numbers can share a register, but a block that was changed isn't there any more. Who only reads it
    /// comes before the change: see [Self::in_order]. And two `let`s with `Slots::new()` have the same value, so in a
    /// term they are the same. If both are changed, the expression is read again, as if for the first time. So there are
    /// as many blocks as the program made, and one that comes from outside, which no expression makes, is refused.
    fn block_at(&mut self, at: (usize, Ty), for_good: bool, line: &mut Line) -> Result<(usize, Ty)> {
        if !at.1.is_block() { return Ok(at) }
        let mut place = at;
        // Each round of a loop would change what is outside of it.
        let lent = for_good && at.0 < self.outside && !self.gone.contains(&at.0);
        if lent || self.gone.contains(&at.0) {
            let key = self.placed[at.0];
            let block = self.bare(key);
            if !for_good && !self.again && self.asking == Asking::No && !self.too_late.contains(&block) {
                let from = self.used.iter().rposition(|&used| used == at.0).ok_or("`read`: a block is gone that nothing used up")?;
                self.wanted = Some(Wanted { block, by: None, from });
                return Err(err(EARLIER))
            }
            let x = self.held(key)?;
            if self.is_path(x) { return if lent { self.refuse(x, LENT) } else { self.refuse(x, GONE) } }
            if self.asking != Asking::No { return Err(err("this takes more than operations")) }
            let ty = self.t.val(at.1)?;
            if lent { self.gone.insert(at.0); }
            let again = std::mem::replace(&mut self.again, true);
            let made = self.value(&self.t.exp(x), ty, line);
            self.again = again;
            place = made?.at[0];
            if lent {
                self.gone.remove(&at.0);
                self.note(key, Held { term: key, at: vec![at] });
            }
        }
        if for_good { self.used.push(place.0); self.is_gone(place.0); }
        Ok(place)
    }

    /// Read an expression. If something in it reads a block that something else in it has used up before,
    /// take all of it back, read the first one first, and then the whole.
    ///
    /// The source has an order, `let x := s.get(0, h); s[0] := 5;`, but a term doesn't: a `let` leaves
    /// its value written out where it is used, and that can be behind the change. So the order is found here. What goes first
    /// is the smallest expression with a value that reads the block and that has a meaning in this place.
    fn in_order<T>(&mut self, key: Key, ty: Local, line: &mut Line, mut read: impl FnMut(&mut Self, &mut Line) -> Result<T>) -> Result<T> {
        if !self.blocks || self.asking != Asking::No { return read(self, line) }
        let (level, bare) = (self.t.level(), self.bare(key));
        loop {
            let before = self.before(line);
            let used = self.used.len();
            let early = self.early.get(&bare).cloned().unwrap_or_default();
            let out = early.into_iter().try_for_each(|first| self.read_early(first, line)).and_then(|()| read(self, line));
            let e = match out { Err(e) if e.message == EARLIER => e, out => return out };
            let wanted = self.wanted.as_mut().unwrap();
            let (inside, known) = (wanted.from >= used, wanted.by.filter(|by| by.0.level() <= level && by.1.level <= level));
            if !inside {
                // The change came before this. If nothing smaller has a meaning out here, this whole expression has.
                if known.is_none() { let ty = self.t.name(ty)?; self.wanted.as_mut().unwrap().by = Some((key, ty)); }
                return Err(e)
            }
            let block = wanted.block;
            self.take_back(before, line);
            let first = known.filter(|by| self.bare(by.0) != bare);
            let early = self.early.entry(bare).or_default();
            match first {
                Some((key, ty)) if !early.iter().any(|x| x.key == key) => early.push(Early { key, ty, block }),
                _ => { self.too_late.insert(block); }
            }
        }
    }

    fn read_early(&mut self, first: Early, line: &mut Line) -> Result<()> {
        let before = self.before(line);
        let (x, ty) = (self.held(first.key)?, self.t.at(first.ty)?);
        match self.value(&self.t.exp(x), ty, line) {
            // It can't be read here, such as a call of the function itself before the test that ends it.
            Err(e) if self.t.el.module.cant_read(&e) => { self.take_back(before, line); self.too_late.insert(first.block); Ok(()) }
            read => read.map(|_| ()),
        }
    }

    /// The same places for something that they are handed to for good.
    fn hand_on(&mut self, at: &[(usize, Ty)], line: &mut Line) -> Result<Vec<(usize, Ty)>> {
        at.iter().map(|&at| self.block_at(at, true, line)).collect()
    }

    fn is_gone(&mut self, at: usize) { if self.gone.insert(at) { self.log.push(Undo::Gone(at)); } }

    /// Code was read that used up these blocks on one of its ways, or on all. Behind it none of them is there.
    fn gone_since(&mut self, from: usize, scope: &Scope) {
        for i in from..self.used.len() { if self.used[i] < scope.size { self.is_gone(self.used[i]); } }
    }

    /// Whether `x` mentions (directly or transitively through definitions) an `extern C fn` axiom,
    /// which cannot be reduced to a compile-time constant and must be evaluated at runtime.
    pub(super) fn uses_extern_c(&mut self, x: Local) -> bool {
        if self.t.el.module.registrations.extern_c.is_empty() { return false }
        let mut stack = vec![x];
        let mut seen = HashSet::default();
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) { continue }
            if let N::Global(id, _) = self.t.el.a.get(cur) && self.decl_uses_extern_c(id) {
                return true;
            }
            let _ = self.t.el.a.get(cur).map(|y, _| { stack.push(y); Ok(y) });
        }
        false
    }

    /// Whether a `Unit`-typed statement `x` invokes a registered resource/linear boundary or
    /// `extern C fn` (e.g. `unpin_buf(g)` or a linear consumer returning `Unit`) whose call
    /// must remain in `Native::Code` in source order rather than being erased because `Unit`
    /// occupies zero machine registers.
    pub(super) fn has_unit_effect(&mut self, x: Local) -> bool {
        let has_res = !self.t.el.module.resource_sigs.is_empty()
            || self.t.el.module.families.values().any(|f| f.linear);
        let has_ext = !self.t.el.module.registrations.extern_c.is_empty();
        if !has_res && !has_ext { return false }
        let mut stack = vec![x];
        let mut seen = HashSet::default();
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) { continue }
            if let N::Global(id, _) = self.t.el.a.get(cur) {
                if self.t.el.module.registrations.extern_c.contains_key(&id) {
                    return true;
                }
                if self.natives.contains_key(&id) {
                    if self.t.el.module.resource_sigs.contains_key(&id) {
                        return true;
                    }
                    if self.natives[&id].iter().any(|e| e.given.iter().any(|&g| self.local_mentions_linear(g))) {
                        return true;
                    }
                    let mut cur_ty = self.t.el.module.db.borrow().decl_type(id).ok();
                    while let Some(t) = cur_ty {
                        let pi_parts = {
                            let db = self.t.el.module.db.borrow();
                            db.view(t).filter(|n| n.tag == k1_arena::Tag::Pi).map(|n| {
                                let mut ch = n.children();
                                (ch.next().unwrap(), ch.next().unwrap())
                            })
                        };
                        let Some((dom, body)) = pi_parts else { break };
                        if self.t.el.module.has_linear_type(dom) {
                            return true;
                        }
                        cur_ty = Some(body);
                    }
                }
            }
            let _ = self.t.el.a.get(cur).map(|y, _| { stack.push(y); Ok(y) });
        }
        false
    }

    fn local_mentions_linear(&self, root: Local) -> bool {
        let mut stack = vec![root];
        let mut seen = HashSet::default();
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) { continue }
            if let N::Global(id, _) = self.t.el.a.get(cur)
                && self.t.el.module.families.get(&id).is_some_and(|f| f.linear)
            {
                return true;
            }
            let _ = self.t.el.a.get(cur).map(|y, _| { stack.push(y); Ok(y) });
        }
        false
    }

    fn decl_uses_extern_c(&mut self, id: u32) -> bool {
        if let Some(&yes) = self.extern_c_decls.get(&id) { return yes }
        if self.t.el.module.registrations.extern_c.contains_key(&id) {
            self.extern_c_decls.insert(id, true);
            return true;
        }
        self.extern_c_decls.insert(id, false);
        let mut found = false;
        if let Some([step_id, _, _]) = self.steps_of(id) && self.decl_uses_extern_c(step_id) {
            found = true;
        }
        if !found && let Some(&Some(body)) = self.t.el.module.definitions.get(id as usize) {
            let referenced: Vec<u32> = {
                let db = self.t.el.module.db.borrow();
                let mut stack = vec![body];
                let mut seen = HashSet::default();
                let mut refs = vec![];
                while let Some(cur) = stack.pop() {
                    if !seen.insert(cur) { continue }
                    let Some(node) = db.view(cur) else { continue };
                    if node.tag == k1_arena::Tag::Const {
                        refs.push(node.operands[0]);
                    }
                    stack.extend(node.children());
                }
                refs
            };
            for cid in referenced {
                if self.decl_uses_extern_c(cid) { found = true; break; }
            }
        }
        self.extern_c_decls.insert(id, found);
        found
    }

    /// A value of a machine type that depends on nothing which is only known when the
    /// program runs. Its variables can stand for constants.
    fn constant(&mut self, e: &Exp, ty: Local, line: &mut Line) -> Result<Option<Held>> {
        if e.args.iter().chain([&e.head]).any(|s| self.t.is_open(s)) { return Ok(None) }
        let Some(t) = self.machine(ty)? else { return self.constants(e, ty, line) };
        // Lanes come from a word or a buffer, which can be the constant.
        // And a block or channel comes from an operation or outside.
        if t.has_lanes() || t.is_uninhabited_in_sum() { return Ok(None) }
        let x = self.t.whole(e)?;
        if !self.t.el.a.is_closed(x) || self.uses_extern_c(x) { return Ok(None) }
        let x = if t == Ty::Bit { self.decided(x)?.unwrap_or(x) } else { x };
        if let Some(held) = self.look(x)? { return Ok(Some(held)) }
        self.constant_of(x, t, line).map(Some)
    }

    /// Each part of a struct that is known is a constant, such as the tables of a pattern. How
    /// the struct is worked out is no matter for the code.
    fn constants(&mut self, e: &Exp, ty: Local, line: &mut Line) -> Result<Option<Held>> {
        let x = self.t.whole(e)?;
        let (N::Global(id, _), ty) = (self.t.el.a.head_of(x), self.t.whnf(ty)?) else { return Ok(None) };
        // One that is written out has its parts already.
        if !self.t.el.a.is_closed(x) || self.uses_extern_c(x) || self.t.el.module.built_by(id).is_some() || matches!(self.t.el.a.get(ty), N::Sigma(..)) { return Ok(None) }
        let Some(parts) = self.known_parts(ty, x)?.filter(|parts| !parts.is_empty()) else { return Ok(None) };
        if let Some(held) = self.look(x)? { return Ok(Some(held)) }
        let mut at = vec![];
        for (part, t) in parts { at.extend(self.constant_of(part, t, line)?.at) }
        self.hold(x, ty, &at).map(Some)
    }

    /// The words and buffers in a struct of structs. `None` if it has a part of another kind,
    /// such as the functions of an instance, or a block of memory.
    fn known_parts(&mut self, ty: Local, x: Local) -> Result<Option<Vec<(Local, Ty)>>> {
        if let Some(t) = self.machine(ty)? { return Ok(matches!(t, Ty::Bit | Ty::Word(_) | Ty::Buffer(_)).then(|| vec![(x, t)])) }
        if self.word_block_item(ty)?.is_some() || self.ch_block_item(ty)?.is_some() || self.kept(ty)?.is_some() || self.lent(ty)?.is_some() { return Ok(None) }
        let ty = self.t.whnf(ty)?;
        if matches!(self.t.el.a.get(ty), N::Pi(..)) && self.speaks(ty, false)?.is_some() { return Ok(None) }
        let mut out = vec![];
        for (x, ty) in self.fields(ty, x)?.unwrap_or_default() {
            let Some(parts) = self.known_parts(ty, x)? else { return Ok(None) };
            out.extend(parts);
        }
        Ok(Some(out))
    }

    /// `true` or `false`, if matches alone decide a closed `Bool`. Then a match on it can
    /// be decided too. This doesn't work out what a processor would, such as
    /// `3000000000 < n`, which only the kernel does fast.
    fn decided(&mut self, mut x: Local) -> Result<Option<Local>> {
        let boolean = self.boolean;
        loop {
            let (module, rules) = (self.t.el.module, &self.rules);
            let open = self.t.el.a.expose(module, x, &|id| rules.contains_key(&id) || module.recursors.get(&id) == Some(&boolean), self.t.d)?;
            let open = self.t.copy(open)?;
            let (N::Global(id, _), args) = self.t.el.a.head_args(open) else { return Ok(None) };
            if module.built_by(id) == Some(boolean) { return Ok(Some(open)) }
            if module.recursors.get(&id) != Some(&boolean) || args.len() < 4 { return Ok(None) }
            // The motive, an arm for each constructor, and what is matched on.
            let Some(on) = self.decided(args[3])? else { return Ok(None) };
            let N::Global(on, _) = self.t.el.a.get(on) else { unreachable!() };
            let arm = args[1 + (on - module.families[&boolean].first_constructor()) as usize];
            x = self.t.apply(arm, &args[4..])?;
        }
    }

    fn constant_of(&mut self, x: Local, t: Ty, line: &mut Line) -> Result<Held> {
        let (op, rule, args) = match t {
            Ty::Bit => ("Op::flag", "Form::flag", vec![x]),
            Ty::Word(w) => ("Op::word", "Form::word", vec![self.t.width(w)?, x]),
            Ty::Buffer(w) => {
                let small = self.small_data()?;
                ("Op::data", "Form::data", vec![self.t.width(w)?, x, small])
            }
            Ty::Thing(_) | Ty::DiskPool | Ty::Channel => return self.refuse(x, "what a program is lent can only come from outside"),
            Ty::Block(_) | Ty::ChBlock => { let why = self.no_block("this writes a block out, place by place. Take one with `replicate(n, None)`, as `Slots::new` does, and write to it"); return self.refuse(x, why) }
            Ty::Lanes(..) | Ty::Answers(_) => unreachable!("lanes that are written out have an operation of their own"),
        };
        let op = self.t.call(op, &args[..args.len().min(2)])?;
        let proof = self.t.call(rule, &args)?;
        let proof = self.t.name(proof)?;
        self.set(op, vec![], x, t, (Reason::Is(proof), None), line)
    }

    /// `b == true` for a test that the kernel evaluates.
    fn small_data(&mut self) -> Result<Local> {
        let (ty, yes) = (self.t.global_id(self.boolean)?, self.bit(true)?);
        self.t.refl(ty, yes)
    }

    fn bit(&mut self, b: bool) -> Result<Local> {
        let ctor = self.t.el.module.families[&self.boolean].named_constructor(if b { "true" } else { "false" }).unwrap();
        self.t.global_id(ctor)
    }

    /// A proof that this test comes out as `want`: it does, or it is a known one.
    fn settled(&mut self, test: Local, want: Local) -> Result<Option<Local>> {
        let x = self.t.whnf(test)?;
        if x == want {
            let ty = self.t.global_id(self.boolean)?;
            return Ok(Some(self.t.refl(ty, want)?))
        }
        for (fact, is, proof) in self.facts.clone() {
            if self.bit(is)? != want { continue }
            let y = self.t.at(fact)?;
            if self.t.el.a.attempt(self.t.el.module, test, y, false).is_ok() { return Ok(Some(self.t.at(proof)?)) }
        }
        Ok(None)
    }

    fn set(&mut self, op: Local, xs: Vec<Place>, x: Local, gives: Ty, why: (Reason, Option<Same>), line: &mut Line) -> Result<Held> {
        if let Some(held) = self.look(x)? { return Ok(held) }
        if line.scope.size >= MOST { return self.refuse(x, TOO_LONG) }
        if self.asking != Asking::No { self.may_ask(op, &xs, x, line)?; }
        let value = self.t.name(x)?;
        let before = line.scope.clone();
        line.scope = self.grow(&line.scope, gives, x)?;
        if gives == Ty::Bit { self.is_test(op, &xs, &mut line.scope)?; }
        line.steps.push(Step::Set { op, xs, value, why, before });
        let key = self.key(x)?;
        let held = Held { term: key, at: vec![(line.scope.size - 1, gives)] };
        self.note(key, held.clone());
        self.say_waiting(key, line)?;
        Ok(held)
    }

    fn value_of(&mut self, view: View, ty: Local, line: &mut Line) -> Result<Held> {
        match view {
            view if self.has_other_way(&view) => match self.or_without(view, line, |me, view, line| me.value_of(view, ty, line))? {
                Ok(held) => Ok(held),
                Err(view) => self.value_of(view, ty, line),
            },
            View::Held(held) => Ok(held),
            View::Op(rule, found) => self.operation(&rule, found, line),
            View::Make { head, params, fields } => {
                let x = self.t.apply(head, &params)?;
                if let Some(t) = self.machine(ty)? {
                    // `true`, or a list or word whose parts are written out.
                    let args = fields.iter().map(|f| self.t.term(f)).collect::<Result<Vec<_>>>()?;
                    let x = self.t.apply(x, &args)?;
                    match t {
                        Ty::Lanes(n, w) => return self.made_of(x, w, n, line),
                        Ty::Answers(n) if let Some((rule, found)) = self.answers_of(x, n)? => {
                            let key = self.key(x)?;
                            return self.value_of(View::Run(key, Run::Same(rule, found)), ty, line)
                        }
                        Ty::Answers(_) => return self.refuse(x, "a vector register holds 16 bytes, and this many answers don't fill one or more of them"),
                        _ if (self.t.el.a.is_closed(x) && !self.uses_extern_c(x)) || t.is_block() => return self.constant_of(x, t, line),
                        _ => {}
                    }
                    return self.refuse(x, "this builds a buffer or word one piece at a time")
                }
                let N::Global(id, ls) = self.t.el.a.get(head) else {
                    // The variables that a loop or an `if` changes, together.
                    let ty = self.t.whnf(ty)?;
                    let N::Sigma(a, b) = self.t.el.a.get(ty) else { return self.refuse(x, "there is no form for a pair of this kind") };
                    let (x, first) = self.field_value(&fields[0], a, line)?;
                    let b = self.t.sub(b, x)?;
                    let (y, second) = self.field_value(&fields[1], b, line)?;
                    let x = self.t.put(N::Pair(ty, x, y))?;
                    return self.hold(x, ty, &[first, second].concat())
                };
                let (x, mut at) = self.made(id, ls, head, params, &fields, line)?;
                if let Some(kept) = self.kept(ty)? {
                    let family = self.t.el.module.built_by(id).unwrap();
                    at = self.keep(&kept, (id - self.t.el.module.families[&family].first_constructor()) as usize, &at, line)?;
                }
                self.hold(x, ty, &at)
            }
            View::Opaque(x) => {
                if !self.runs(ty)? {
                    return Ok(Held { term: self.key(x)?, at: vec![] })
                }
                if self.blocks
                    && let Some((w, proj)) = self.word_struct(ty)?
                    && let Some(rewritten) = self.try_unwrap_slot_get_value(x, w, proj)?
                {
                    let word_ty = self.t.val(Ty::Word(w))?;
                    let held = self.value(&self.t.exp(rewritten), word_ty, line)?;
                    return self.hold(x, ty, &held.at);
                }
                let key = self.key(x)?;
                let bare = self.bare(key);
                if self.known.contains_key(&bare) { return self.refuse(x, GONE) }
                let called = matches!(self.t.el.a.head_args(x), (N::Var(_), args) if !args.is_empty());
                self.refuse(x, if called { "the function that is called here isn't known" } else { "this is not there at run time" })
            }
            View::Run(..) | View::Never(..) if self.asking != Asking::No && !matches!(view, View::Run(_, Run::Same(..))) => Err(err("this takes more than operations")),
            other => {
                // Something with control flow of its own. From here on it is known
                // by the way it was written, for each use of it that comes later.
                let key = if let View::Run(key, _) = &other { Some(*key) } else { None };
                let (us, put) = self.put_all(ty)?;
                let ty_w = self.t.whnf(ty)?;
                if us.is_empty() && !matches!(self.t.el.a.get(ty_w), N::Unit(_)) {
                    let x = self.view_term(&other)?;
                    return self.refuse(x, "a value of this type is used where it has to be stored, and it has no form in registers")
                }
                let mut outs = vec![us.clone()];
                outs.extend(line.outs.iter().cloned());
                let dest = self.dest(outs, To::Label(0), ty, put)?;
                let used = self.used.len();
                let first = if let View::Run(_, Run::Same(rule, found)) = other {
                    let (equation, same) = self.equation(&rule, found, line)?;
                    self.same_in_vain(&rule, key.unwrap(), equation[2])?;
                    let (e, ty1) = (self.t.exp(equation[2]), self.t.shift(ty, 1)?);
                    let mark = self.log.len();
                    let inside = |line: &Line| Line { scope: line.scope.clone(), steps: vec![], outs: dest.outs.clone() };
                    let mut steps = inside(line);
                    let mut view = self.view(e.clone(), &mut steps)?;
                    if steps.steps.iter().all(|step| matches!(step, Step::Set { .. })) && let View::Op(op, found) = view {
                        if let Some(held) = self.on_line(equation, same, &op, found, steps, line)? {
                            self.t.ctx.pop();
                            self.note(key.unwrap(), held.clone());
                            return Ok(held)
                        }
                        if self.asking != Asking::No { return Err(err("this takes more than operations")) }
                        self.forget(mark);
                        self.used.truncate(used);
                        steps = inside(line);
                        view = self.view(e, &mut steps)?;
                    }
                    let end = self.end(view, ty1, &mut steps, &dest)?;
                    let rest = self.finish(steps, end, &dest, mark)?;
                    self.by_equation(equation, rest, &line.scope, &dest)?
                } else { self.tail_of(other, ty, line.scope.clone(), &dest)? };
                self.gone_since(used, &line.scope);
                let x = self.t.at(first.value)?;
                let before = line.scope.clone();
                let mut at = vec![];
                for (part, t) in self.parts(ty, x)? {
                    at.push((line.scope.size, t));
                    line.scope = self.grow(&line.scope, t, part)?;
                }
                let parts: Vec<_> = self.parts(ty, x)?.into_iter().map(|p| p.0).collect();
                let values = self.t.tuple(&us, &parts)?;
                line.steps.push(Step::Block { first, us, values: self.t.name(values)?, before });
                let held = self.hold(x, ty, &at)?;
                if let Some(key) = key { self.note(key, held.clone()); }
                Ok(held)
            }
        }
    }

    /// Whether a value of this type has a part that is there at run time.
    fn runs(&mut self, ty: Local) -> Result<bool> { Ok(!self.parts_types(ty)?.is_empty()) }

    fn grow(&mut self, scope: &Scope, t: Ty, x: Local) -> Result<Scope> {
        let key = self.key(x)?;
        self.placed.truncate(scope.size);
        self.placed.push(key);
        let x = self.held(key)?;
        self.t.grow(scope, t, x)
    }

    // Ways out.

    /// `values` leaving to label `k`.
    fn leaving(&mut self, outs: &[Vec<Ty>], k: usize, values: Local) -> Result<Local> {
        let or = self.t.known("Or")?;
        let family = &self.t.el.module.families[&or];
        let (inl, inr) = (family.named_constructor("Inl").unwrap(), family.named_constructor("Inr").unwrap());
        let (inl, inr) = (self.t.global_id(inl)?, self.t.global_id(inr)?);
        let mut x = values;
        for i in (0..=k).rev() {
            let (us, rest) = (self.t.vals(&outs[i])?, self.t.ways(outs[i + 1..].iter())?);
            let rest = self.t.left(rest)?;
            x = self.t.apply(if i == k { inl } else { inr }, &[us, rest, x])?;
        }
        Ok(x)
    }

    /// A destination for values of type `ty`. `put` gives what is handed over.
    fn dest(&mut self, outs: Vec<Vec<Ty>>, to: To, ty: Local, put: Local) -> Result<Dest> {
        let To::Label(k) = to else { unreachable!() };
        self.t.ctx.push(ty);
        let (x, put) = (self.t.var(0)?, self.t.shift(put, 1)?);
        let values = self.t.el.a.put(N::App(put, x))?;
        let values = self.t.el.a.beta(values)?;
        let values = self.t.copy(values)?;
        let body = self.leaving(&outs, k, values)?;
        let out = self.t.leave(body)?;
        self.dest_of(outs, to, out)
    }

    fn dest_of(&mut self, outs: Vec<Vec<Ty>>, to: To, out: Local) -> Result<Dest> {
        let ways = self.t.ways(outs.iter())?;
        Ok(Dest { outs: outs.into(), ways, out: self.t.name(out)?, to })
    }

    /// The type of a choice, and what each constructor hands over.
    fn choice(&mut self, ty: Local) -> Result<Option<(Local, Vec<Way>)>> {
        let Some((id, ls, params, ctors)) = self.choices(ty)? else { return Ok(None) };
        let ty = self.t.put(N::Global(id, ls))?;
        let ty = self.t.apply(ty, &params)?;
        let mut out = vec![];
        for c in ctors {
            let rest = self.t.el.a.fields(self.t.el.module, c, ls, &params)?;
            let mut rest = self.t.copy(rest)?;
            let head = self.t.put(N::Global(c, ls))?;
            let head = self.t.apply(head, &params)?;
            // Each domain is in the context of the fields before it.
            let (mut domains, mut us) = (vec![], vec![]);
            while let N::Pi(a, b) = self.t.el.a.get(rest) {
                us.extend(self.parts_types(a)?);
                self.t.ctx.push(a);
                domains.push(a);
                rest = b;
            }
            for _ in &domains { self.t.ctx.pop(); }
            out.push((head, domains, us));
        }
        Ok(Some((ty, out)))
    }

    /// A function of a choice, from what it is for each constructor, given the
    /// fields as terms.
    fn by_choice(&mut self, ty: Local, result: Local, arms: &[Way], arm: impl FnMut(&mut Self, usize, &[Local]) -> Result<Local>) -> Result<Local> {
        let x = self.by_arms(ty, result, arms, arm)?;
        self.t.ctx.push(ty);
        let (x, v) = (self.t.shift(x, 1)?, self.t.var(0)?);
        let x = self.t.apply(x, &[v])?;
        self.t.leave(x)
    }

    /// The same for the choice `x`.
    fn by_cases(&mut self, ty: Local, result: Local, arms: &[Way], x: Local, arm: impl FnMut(&mut Self, usize, &[Local]) -> Result<Local>) -> Result<Local> {
        let f = self.by_arms(ty, result, arms, arm)?;
        self.t.apply(f, &[x])
    }

    fn by_arms(&mut self, ty: Local, result: Local, arms: &[Way], mut arm: impl FnMut(&mut Self, usize, &[Local]) -> Result<Local>) -> Result<Local> {
        let (N::Global(id, ls), params) = self.t.el.a.head_args(ty) else { unreachable!() };
        let motive = self.t.shift(result, 1)?;
        let motive = self.t.lam(ty, motive)?;
        let mut x = self.recursor(id, ls, &params)?;
        x = self.t.apply(x, &[motive])?;
        for (k, (_, domains, _)) in arms.iter().enumerate() {
            for &a in domains { self.t.ctx.push(a); }
            let fields = (0..domains.len()).rev().map(|i| self.t.var(i)).collect::<Result<Vec<_>>>()?;
            let mut body = arm(self, k, &fields)?;
            for _ in domains { body = self.t.leave(body)?; }
            x = self.t.apply(x, &[body])?;
        }
        Ok(x)
    }

    fn recursor(&mut self, id: u32, ls: u32, params: &[Local]) -> Result<Local> {
        let rec = self.t.el.module.families[&id].rec;
        let rec = self.t.el.a.levels.rec(rec, ls, 0)?;
        let rec = self.t.put(rec)?;
        self.t.apply(rec, params)
    }

    /// All that a constructor hands over, given its fields. The domains start
    /// `by` entries before the end of the context.
    fn handed(&mut self, domains: &[Local], fields: &[Local], by: usize) -> Result<Vec<Local>> {
        let mut out = vec![];
        let base = self.t.level() - by;
        for (i, &ty) in domains.iter().enumerate() {
            let ty = self.t.term(&Src { x: ty, env: None, level: base + i, of: None })?;
            out.extend(self.parts(ty, fields[i])?.into_iter().map(|p| p.0));
        }
        Ok(out)
    }

    /// The same destination, seen from inside a block or loop.
    fn inner(&mut self, dest: &Dest, new: &[Vec<Ty>]) -> Result<Dest> {
        if new.is_empty() { return Ok(dest.clone()) }
        let mut outs = new.to_vec();
        outs.extend(dest.outs.iter().cloned());
        let out = self.t.at(dest.out)?;
        let ty = self.type_of_out(dest)?;
        self.t.ctx.push(ty);
        let (out, x) = (self.t.shift(out, 1)?, self.t.var(0)?);
        let mut x = self.t.apply(out, &[x])?;
        let or = self.t.known("Or")?;
        let inr = self.t.el.module.families[&or].named_constructor("Inr").unwrap();
        let inr = self.t.global_id(inr)?;
        for i in (0..new.len()).rev() {
            let (us, rest) = (self.t.vals(&outs[i])?, self.t.ways(outs[i + 1..].iter())?);
            let rest = self.t.left(rest)?;
            x = self.t.apply(inr, &[us, rest, x])?;
        }
        let out = self.t.leave(x)?;
        let by = new.len();
        let to = match &dest.to {
            To::Label(k) => To::Label(k + by),
            To::Each(ks) => To::Each(ks.iter().map(|k| k + by).collect::<Vec<_>>().into()),
            To::Turn { again, state, done } => To::Turn { again: again + by, state: *state, done: Rc::new(self.inner(done, new)?) },
            To::Or { other, gone, done } => To::Or { other: other + by, gone: Rc::clone(gone), done: Rc::new(self.inner(done, new)?) },
        };
        self.dest_of(outs, to, out)
    }

    /// `out` is a function, whose parameter has the type of what leaves.
    fn type_of_out(&mut self, dest: &Dest) -> Result<Local> {
        let mut f = dest.out.f;
        for _ in 0..dest.out.level { let N::Lam(_, b) = self.t.el.a.get(f) else { unreachable!() }; f = b; }
        let N::Lam(ty, _) = self.t.el.a.get(f) else { unreachable!() };
        self.t.term(&Src { x: ty, env: None, level: dest.out.level, of: None })
    }

    fn out(&mut self, dest: &Dest, x: Local) -> Result<Local> {
        let out = self.t.at(dest.out)?;
        self.t.apply(out, &[x])
    }

    pub(super) fn foreign_env(&mut self) -> Result<Local> { self.t.var(self.t.level() - 1) }

    pub(super) fn foreign(&mut self) -> Result<Local> {
        let env = self.foreign_env()?;
        self.t.call("ForeignEnv::fe", &[env])
    }

    pub(super) fn program(&mut self) -> Result<Local> {
        self.t.var(self.t.level() - 1 - usize::from(self.foreign_mode))
    }

    pub(super) fn call_read(&mut self, name: &'static str, before_p: &[Local], from_p: &[Local]) -> Result<Local> {
        if !self.foreign_mode {
            let mut args = Vec::with_capacity(before_p.len() + from_p.len());
            args.extend_from_slice(before_p);
            args.extend_from_slice(from_p);
            return self.t.call(name, &args)
        }
        let on_name = match name {
            "Reads" => "ReadsOn",
            "read_jump" => "read_jump_on",
            "read_set" => "read_set_on",
            "read_block" => "read_block_on",
            "read_split" => "read_split_on",
            "read_shared" => "read_shared_on",
            "read_if" => "read_if_on",
            "read_loop" => "read_loop_on",
            "read_call" => "read_call_on",
            "read_same" => "read_same_on",
            "with_small" => "with_small_on",
            "read_never" => "read_never_on",
            "read_other" => "read_other_on",
            _ => unreachable!("unknown read theorem {name}"),
        };
        let env = self.foreign_env()?;
        let mut args = Vec::with_capacity(before_p.len() + 1 + from_p.len());
        args.extend_from_slice(before_p);
        args.push(env);
        args.extend_from_slice(from_p);
        self.t.call(on_name, &args)
    }

    fn done(&mut self, code: Local, proof: Local, value: Local, dest: &Dest) -> Result<Read> {
        let left = self.out(dest, value)?;
        let r = Read { code, proof: self.t.name(proof)?, value: self.t.name(value)?, left: self.t.name(left)? };
        Ok(r)
    }

    // Code that ends by leaving.

    fn tail(&mut self, e: Exp, ty: Local, scope: Scope, dest: &Dest) -> Result<Read> { self.reading(&e.head.clone(), |me| me.tail_now(e, ty, scope, dest)) }

    fn tail_now(&mut self, e: Exp, ty: Local, scope: Scope, dest: &Dest) -> Result<Read> {
        let mark = self.log.len();
        let mut line = Line { scope, steps: vec![], outs: dest.outs.clone() };
        self.say_facts(&mut line)?;
        let key = if self.blocks { let x = self.t.whole(&e)?; self.key(x)? } else { Key::Var(0) };
        let end = self.in_order(key, ty, &mut line, |me, line| {
            let view = match (me.machine(ty)?.is_some()).then(|| me.constant(&e, ty, line)).transpose()?.flatten() {
                Some(held) => View::Held(held),
                None => me.view(e.clone(), line)?,
            };
            me.end(view, ty, line, dest)
        })?;
        self.finish(line, end, dest, mark)
    }

    fn tail_of(&mut self, view: View, ty: Local, scope: Scope, dest: &Dest) -> Result<Read> {
        let mark = self.log.len();
        let mut line = Line { scope, steps: vec![], outs: dest.outs.clone() };
        let end = self.end(view, ty, &mut line, dest)?;
        self.finish(line, end, dest, mark)
    }

    fn finish(&mut self, line: Line, mut end: Read, dest: &Dest, mark: usize) -> Result<Read> {
        self.forget(mark);
        if line.steps.is_empty() { return Ok(end) }
        // Each proof is used once, by the step before it. Closing it there would
        // have the kernel start over with new variables at every step.
        let mut h = self.t.at(end.proof)?;
        for step in line.steps.into_iter().rev() {
            let (p, r) = (self.program()?, self.t.at(end.left)?);
            (end.code, h) = match step {
                Step::Set { op, xs, value, why: (reason, same), before } => {
                    let (at, vs): (Vec<_>, Vec<_>) = xs.into_iter().unzip();
                    let vs = vs.into_iter().map(|v| self.held(v)).collect::<Result<Vec<_>>>()?;
                    let (env, x, places) = (self.t.at(before.env)?, self.held(Key::Fun(value))?, self.t.places(before.ts, &at)?);
                    let us: Vec<_> = at.iter().map(|x| x.1).collect();
                    let (given, has) = (self.t.tuple(&us, &vs)?, self.t.has_all(before.ts, env, &at, &vs)?);
                    let small = self.t.call("Small", &[before.ts, env])?;
                    self.t.ctx.push(small);
                    let s = self.t.var(0)?;
                    let mut is = self.reason(&reason, &before, s)?;
                    if let Some(same) = same {
                        let (y, equal) = self.same_at(&same, &before, s)?;
                        let (given, x) = (self.t.shift(given, 1)?, self.t.shift(x, 1)?);
                        is = self.t.call("computes_same", &[op, given, x, y, equal, is])?;
                    }
                    let is = self.t.leave(is)?;
                    (self.t.call("Code::set", &[dest.ways, before.ts, op, places, end.code])?,
                        self.call_read("read_set", &[], &[p, dest.ways, before.ts, op, places, end.code, env, given, x, r, has, is, h])?)
                }
                Step::Block { first, us, values, before } => {
                    let (env, values, us_) = (self.t.at(before.env)?, self.t.at(values)?, self.t.tys(&us)?);
                    let g = self.t.at(first.proof)?;
                    (self.t.call("Code::block", &[dest.ways, before.ts, us_, first.code, end.code])?,
                        self.call_read("read_block", &[], &[p, dest.ways, before.ts, us_, first.code, end.code, env, values, r, g, h])?)
                }
            };
        }
        end.proof = self.t.name(h)?;
        Ok(end)
    }

    fn end(&mut self, view: View, ty: Local, line: &mut Line, dest: &Dest) -> Result<Read> {
        if self.has_other_way(&view) {
            return match self.or_without(view, line, |me, view, line| me.end(view, ty, line, dest))? {
                Ok(read) => Ok(read),
                Err(view) => self.end(view, ty, line, dest),
            }
        }
        if let Some(whole) = self.whole_match(&view)? && let Some(read) = self.shared(whole, ty, line, dest)? { return Ok(read) }
        match (view, &dest.to) {
            (View::Run(_, Run::Cases(cases)), _) if cases.family == self.boolean => self.branch(*cases, ty, line, dest),
            (View::Run(_, Run::Cases(cases)), _) => match self.inward(&cases, ty, line, dest)? {
                Some(read) => Ok(read),
                None => self.split(*cases, ty, line, dest),
            },
            (View::Run(_, Run::Loop { s, r, l, start }), To::Label(_) | To::Each(_)) => self.repeat(s, r, l, start, line, dest),
            (View::Never(h, value), _) => {
                let (p, env) = (self.program()?, self.t.at(line.scope.env)?);
                let r = self.out(dest, value)?;
                let code = self.t.call("never", &[dest.ways, line.scope.ts])?;
                let proof = self.call_read("read_never", &[], &[p, dest.ways, line.scope.ts, env, r, h])?;
                self.done(code, proof, value, dest)
            }
            (View::Run(key, Run::Same(rule, found)), _) => {
                let (equation, _) = self.equation(&rule, found, line)?;
                self.same_in_vain(&rule, key, equation[2])?;
                let e = self.t.exp(equation[2]);
                let ty1 = self.t.shift(ty, 1)?;
                let rest = self.tail(e, ty1, line.scope.clone(), dest)?;
                self.by_equation(equation, rest, &line.scope, dest)
            }
            (View::Run(_, Run::Cast { motive, base, proof }), _) => self.cast(motive, base, proof, ty, line, dest),
            (view @ View::Run(_, Run::Call { .. }), To::Label(_)) if self.kept(ty)?.is_some() => self.made_again(view, ty, line, dest),
            (View::Held(held), To::Each(labels)) => { let labels = labels.clone(); self.which(&held, ty, line, dest, &labels) }
            (View::Run(_, Run::Call { f, by, args }), To::Label(_) | To::Each(_)) => self.call(f, by, args, line, dest),
            (View::Make { head, params, fields }, To::Each(labels)) => {
                let N::Global(id, ls) = self.t.el.a.get(head) else { unreachable!() };
                if id == self.t.id("Pair::mk") && self.paired_choice(ty)?.is_some() {
                    return self.leave_paired(params, fields, line, dest, labels)
                }
                let family = self.t.el.module.built_by(id).unwrap();
                let k = labels[(id - self.t.el.module.families[&family].first_constructor()) as usize];
                let (x, at) = self.made(id, ls, head, params, &fields, line)?;
                self.jump(k, &at, x, line, dest)
            }
            (View::Make { head, params, fields }, To::Or { other, gone, done }) => {
                let x = self.t.apply(head, &params)?;
                let Some(field) = fields.first() else {
                    gone.borrow_mut().extend(&self.gone);
                    return self.jump(*other, &[], x, line, dest)
                };
                let rest = self.tail(Exp { head: field.clone(), args: vec![] }, params[0], line.scope.clone(), done)?;
                let (y, proof) = (self.t.at(rest.value)?, self.t.at(rest.proof)?);
                let x = self.t.apply(x, &[y])?;
                self.done(rest.code, proof, x, dest)
            }
            (View::Make { head, params, fields }, To::Turn { again, state, done }) => {
                let N::Global(id, _) = self.t.el.a.get(head) else { unreachable!() };
                let mut x = self.t.apply(head, &params)?;
                let field = Exp { head: fields[0].clone(), args: vec![] };
                if id == self.t.id("Done") {
                    let rest = self.tail(field, params[1], line.scope.clone(), done)?;
                    let y = self.t.at(rest.value)?;
                    x = self.t.apply(x, &[y])?;
                    let proof = self.t.at(rest.proof)?;
                    return self.done(rest.code, proof, x, dest)
                }
                let state = self.t.at(*state)?;
                // The next state, whatever the proof is that it is smaller.
                let next = match self.view(field, line)? {
                    View::Make { head, params, fields } => {
                        let held = self.value(&Exp { head: fields[0].clone(), args: vec![] }, state, line)?;
                        let (s, less) = (self.held(held.term)?, self.t.term(&fields[1])?);
                        let next = self.t.apply(head, &params)?;
                        (self.t.apply(next, &[s, less])?, held.at)
                    }
                    other => { let x = self.view_term(&other)?; return self.refuse(x, "the next state of this loop isn't written out") }
                };
                x = self.t.apply(x, &[next.0])?;
                self.jump(*again, &next.1, x, line, dest)
            }
            (view, To::Label(k)) => {
                let held = self.value_of(view, ty, line)?;
                let x = self.held(held.term)?;
                self.jump(*k, &held.at, x, line, dest)
            }
            (view, _) => {
                let x = self.view_term(&view)?;
                self.refuse(x, "there is no code that decides which constructor this is")
            }
        }
    }

    /// Code for `y`, where `x == y`, is code for `x`. The equation is what `equation`
    /// gives, and the innermost entry of the context is the one that it leaves there.
    fn by_equation(&mut self, [ty, x, _, is]: [Local; 4], rest: Read, scope: &Scope, dest: &Dest) -> Result<Read> {
        let (p, env, out, h, y) = (self.program()?, self.t.at(scope.env)?, self.t.at(dest.out)?, self.t.at(rest.proof)?, self.t.at(rest.value)?);
        let proof = self.call_read("read_same", &[ty], &[p, dest.ways, scope.ts, rest.code, env, out, x, y, is, h])?;
        // The source doesn't mention that proof.
        let x = self.t.without(x)?;
        let h = self.t.leave(proof)?;
        let (p, env, r) = (self.program()?, self.t.at(scope.env)?, self.out(dest, x)?);
        let proof = self.call_read("with_small", &[], &[p, dest.ways, scope.ts, rest.code, env, r, h])?;
        self.done(rest.code, proof, x, dest)
    }

    /// `x` as a single operation, where `x == y`, and `y` is that operation after the
    /// steps in `inside`. Such a value needs no block, and what the operation takes is
    /// there for later code too.
    fn on_line(&mut self, [_, x, ..]: [Local; 4], same: Same, rule: &Rule, found: forms::Found, mut inside: Line, line: &mut Line) -> Result<Option<Held>> {
        let level = self.t.level() - 1;
        inside.outs = line.outs.clone();
        let x = self.t.without(x)?;
        let x1 = self.t.shift(x, 1)?;
        let held = self.operation_as(rule, found, Some((x1, same)), &mut inside)?;
        // The line doesn't have the innermost entry of the context.
        let fits = inside.steps.iter().all(|step| match step {
            Step::Set { value, why: (reason, _), before, .. } => value.level <= level && before.env.level <= level && self.is_within(reason, level),
            Step::Block { first, values, before, .. } => [first.proof, first.value, first.left, *values, before.env].iter().all(|f| f.level <= level),
        });
        if !fits { return Ok(None) }
        line.steps.append(&mut inside.steps);
        line.scope = inside.scope;
        Ok(Some(held))
    }

    /// Hand over values that are in scope.
    fn jump(&mut self, k: usize, at: &[(usize, Ty)], x: Local, line: &mut Line, dest: &Dest) -> Result<Read> {
        let at = self.hand_on(at, line)?;
        let (r, left) = (self.out(dest, x)?, self.t.left(dest.ways)?);
        let is = self.t.refl(left, r)?;
        self.jump_as(k, &at, x, is, line, dest)
    }

    /// The same, where `is` proves that this is how `x` leaves. The blocks are ones that can be handed on.
    fn jump_as(&mut self, k: usize, at: &[(usize, Ty)], x: Local, is: Local, line: &Line, dest: &Dest) -> Result<Read> {
        let us: Vec<_> = at.iter().map(|p| p.1).collect();
        let (ts, env, us_) = (line.scope.ts, self.t.at(line.scope.env)?, self.t.tys(&us)?);
        let (label, places, p) = (self.t.label(&dest.outs, k)?, self.t.places(ts, at)?, self.program()?);
        let r = self.out(dest, x)?;
        let vs = at.iter().map(|p| self.held(self.placed[p.0])).collect::<Result<Vec<_>>>()?;
        let (given, has) = (self.t.tuple(&us, &vs)?, self.t.has_all(ts, env, at, &vs)?);
        let code = self.t.call("Code::jump", &[dest.ways, ts, us_, label, places])?;
        let proof = self.call_read("read_jump", &[], &[p, dest.ways, ts, us_, label, places, env, given, r, has, is])?;
        self.done(code, proof, x, dest)
    }

    /// `x = J(motive, base, proof)` is `base` in every register. Only its type is
    /// another one. So `base` goes to the same label, and leaves as `x` does:
    /// by the equation, for which that is so if both ends are the same.
    fn cast(&mut self, motive: Local, base: Src, proof: Local, ty: Local, line: &mut Line, dest: &Dest) -> Result<Read> {
        let why = "this equation changes the type of a value, and there is no form for that here. Give the value a name with `let` first";
        let (N::Lam(all, says), To::Label(k)) = (self.t.el.a.get(motive), &dest.to) else { return self.refuse(proof, why) };
        // `motive` is `λ (z: all) (h: a == z). type`.
        let N::Lam(says, _) = self.t.el.a.get(says) else { return self.refuse(proof, why) };
        self.t.ctx.push(all);
        let says = self.t.whnf(says)?;
        self.t.ctx.pop();
        let N::Id(_, start, _) = self.t.el.a.get(says) else { return self.refuse(proof, why) };
        let start = self.t.without(start)?;
        let same = self.t.refl(all, start)?;
        let first = self.t.apply(motive, &[start, same])?;
        let us = self.parts_types(ty)?;
        let (vs, put) = self.put_all(first)?;
        if us != vs { return self.refuse(proof, "this equation changes the type of a value to one that has another form in registers") }
        let there = self.dest(dest.outs.to_vec(), To::Label(*k), first, put)?;
        let rest = self.tail(Exp { head: base.clone(), args: vec![] }, first, line.scope.clone(), &there)?;
        // `out(J(motive, base, h)) == out(base)`, for every end `z` of `h`.
        let base = self.t.term(&base)?;
        let left = self.t.left(dest.ways)?;
        let (goal, is) = {
            self.t.ctx.push(all);
            self.t.ctx.push(says);
            let (m, b, z, h) = (self.t.shift(motive, 2)?, self.t.shift(base, 2)?, self.t.var(1)?, self.t.var(0)?);
            let ty = self.t.apply(m, &[z, h])?;
            let (_, put) = self.put_all(ty)?;
            let any = self.dest(dest.outs.to_vec(), To::Label(*k), ty, put)?;
            let x = self.t.put(N::J(m, b, h))?;
            let (x, y, left) = (self.out(&any, x)?, self.out(&there, b)?, self.t.shift(left, 2)?);
            let goal = self.t.put(N::Id(left, x, y))?;
            let goal = self.t.leave(goal)?;
            let goal = self.t.leave(goal)?;
            let y = self.out(&there, base)?;
            (goal, self.t.refl(left, y)?)
        };
        let is = self.t.put(N::J(goal, is, proof))?;
        let x = self.t.put(N::J(motive, base, proof))?;
        let (p, env, h) = (self.program()?, self.t.at(line.scope.env)?, self.t.at(rest.proof)?);
        let (x_out, y_out) = (self.out(dest, x)?, self.out(&there, base)?);
        let left = self.t.left(dest.ways)?;
        let itself = { let r = self.t.var(0)?; self.t.lam(left, r)? };
        let proof = self.call_read("read_same", &[left], &[p, dest.ways, line.scope.ts, rest.code, env, itself, x_out, y_out, is, h])?;
        self.done(rest.code, proof, x, dest)
    }

    /// `if`, and any other match on a bit.
    fn branch(&mut self, cases: Cases, ty: Local, line: &mut Line, dest: &Dest) -> Result<Read> {
        let bool_ = self.t.global_id(self.boolean)?;
        let held = self.value_of(cases.on, bool_, line)?;
        let b = self.held(held.term)?;
        let facts = self.facts(cases.motive, bool_, b, &cases.extra)?;
        // If `b` is already known to be true/false in an enclosing branch arm, fold directly
        // via `J` on the enclosing proof `b = c` without emitting a duplicate branch.
        let mut known_branch = None;
        for (fact_b, is, proof_fun) in self.branch_facts.clone() {
            let y = self.t.at(fact_b)?;
            if y == b || self.t.el.a.attempt(self.t.el.module, b, y, false).is_ok() {
                known_branch = Some((is, self.t.at(proof_fun)?));
                break;
            }
        }
        if let Some((truth, proof)) = known_branch {
            let arm0 = self.t.term(&cases.arms[0])?;
            let arm1 = self.t.term(&cases.arms[1])?;
            let extras: Vec<Local> = cases.extra.iter().map(|e| self.t.term(e)).collect::<Result<_>>()?;
            let mut lhs = self.t.apply(cases.head, &[arm0, arm1, b])?;
            lhs = self.t.apply(lhs, &extras)?;
            let rhs_args: Vec<Local> = extras.iter().zip(&facts).map(|(&e, &f)| if f { proof } else { e }).collect();
            let rhs = self.t.apply(if truth { arm1 } else { arm0 }, &rhs_args)?;
            self.t.ctx.push(bool_);
            let (b1, z) = (self.t.shift(b, 1)?, self.t.var(0)?);
            let q_ty = self.t.put(N::Id(bool_, b1, z))?;
            self.t.ctx.push(q_ty);
            let (z, q) = (self.t.var(1)?, self.t.var(0)?);
            let (ty2, lhs2, head2, arm0_2, arm1_2) = (
                self.t.shift(ty, 2)?, self.t.shift(lhs, 2)?, self.t.shift(cases.head, 2)?,
                self.t.shift(arm0, 2)?, self.t.shift(arm1, 2)?,
            );
            let mut q_args = vec![];
            for (&e, &f) in extras.iter().zip(&facts) {
                q_args.push(if f { q } else { self.t.shift(e, 2)? });
            }
            let mut at_z = self.t.apply(head2, &[arm0_2, arm1_2, z])?;
            at_z = self.t.apply(at_z, &q_args)?;
            let goal = self.t.put(N::Id(ty2, lhs2, at_z))?;
            let goal = self.t.leave(goal)?;
            let goal = self.t.leave(goal)?;
            let base = self.t.refl(ty, lhs)?;
            let is = self.t.put(N::J(goal, base, proof))?;
            let env = self.t.at(line.scope.env)?;
            let small = self.t.call("Small", &[line.scope.ts, env])?;
            self.t.ctx.push(small);
            let equation = [self.t.shift(ty, 1)?, self.t.shift(lhs, 1)?, self.t.shift(rhs, 1)?, self.t.shift(is, 1)?];
            let e = self.t.exp(equation[2]);
            let rest = self.tail(e, equation[0], line.scope.clone(), dest)?;
            return self.by_equation(equation, rest, &line.scope, dest);
        }
        let mut arms = vec![];
        let mut minors = vec![];
        for (k, arm) in cases.arms.iter().enumerate() {
            let c = self.bit(k == 1)?;
            let fact = self.t.put(N::Id(bool_, b, c))?;
            self.t.ctx.push(fact);
            let q = self.t.var(0)?;
            let b_here = self.t.shift(b, 1)?;
            let bf_len = self.branch_facts.len();
            self.branch_facts.push((self.t.name(b_here)?, k == 1, self.t.name(q)?));
            let q = self.t.src(q);
            let args = cases.extra.iter().zip(&facts).map(|(x, &fact)| if fact { q.clone() } else { x.clone() }).collect();
            let ty = self.t.shift(ty, 1)?;
            let mut scope = line.scope.clone();
            if k == 1 { scope.facts.is_true(held.at[0].0); }
            let read_res = match if k == 0 { self.other_arm(b, &Exp { head: arm.clone(), args: Vec::clone(&args) }, line, dest)? } else { None } {
                Some(read) => Ok(read),
                None => self.tail(Exp { head: arm.clone(), args }, ty, scope, dest),
            };
            self.branch_facts.truncate(bf_len);
            let read = read_res?;
            let proof = self.t.at(read.proof)?;
            let value = self.t.at(read.value)?;
            let proof = self.t.leave(proof)?;
            minors.push(match facts[..] {
                [] => self.t.without(value)?,
                [true] => self.t.lam(fact, value)?,
                _ => self.t.term(arm)?,
            });
            arms.push((read.code, proof));
        }
        let matched = |me: &mut Self, by: usize, c: Local, q: Option<Local>| -> Result<Local> {
            let mut x = me.t.shift(cases.head, by)?;
            for &m in &minors { let m = me.t.shift(m, by)?; x = me.t.apply(x, &[m])?; }
            x = me.t.apply(x, &[c])?;
            for (e, &fact) in cases.extra.iter().zip(&facts) {
                let e = match q { Some(q) if fact => q, _ => me.t.term(e)? };
                x = me.t.apply(x, &[e])?;
            }
            Ok(x)
        };
        let value = matched(self, 0, b, None)?;
        // What the code leaves with, for either way that the test comes out.
        self.t.ctx.push(bool_);
        let (b1, c) = (self.t.shift(b, 1)?, self.t.var(0)?);
        let fact = self.t.put(N::Id(bool_, b1, c))?;
        self.t.ctx.push(fact);
        let (c, q) = (self.t.var(1)?, self.t.var(0)?);
        let x = matched(self, 2, c, Some(q))?;
        let x = self.out(dest, x)?;
        let x = self.t.leave(x)?;
        let either = self.t.leave(x)?;
        let (p, ts, env) = (self.program()?, line.scope.ts, self.t.at(line.scope.env)?);
        let place = self.t.place(ts, held.at[0])?;
        let is = self.t.holds_at(Ty::Bit, b)?;
        let ((no, n), (yes, y)) = (arms[0], arms[1]);
        let code = self.t.call("Code::branch", &[dest.ways, ts, place, yes, no])?;
        let proof = self.call_read("read_if", &[], &[p, dest.ways, ts, place, yes, no, env, b, is, either, y, n])?;
        self.done(code, proof, value, dest)
    }

    /// The arm `e` for `b == false`, whose proof is the innermost entry of the context, if the line before found that `b` always
    /// holds. Nothing gets there, so it needn't be anything that code can compute.
    fn other_arm(&mut self, b: Local, e: &Exp, line: &Line, dest: &Dest) -> Result<Option<Read>> {
        let (yes, b) = (self.bit(true)?, self.t.shift(b, 1)?);
        let always = self.t.call("Op::flag", &[yes])?;
        let mut why = None;
        for step in &line.steps {
            if let Step::Set { op, value, why: (reason, None), .. } = step && *op == always && self.held(Key::Fun(*value))? == b { why = Some(reason.clone()); }
        }
        let Some(why) = why else { return Ok(None) };
        let (p, ts, env, no) = (self.program()?, line.scope.ts, self.t.at(line.scope.env)?, self.t.var(0)?);
        let x = self.t.whole(e)?;
        let r = self.out(dest, x)?;
        let small = self.t.call("Small", &[ts, env])?;
        self.t.ctx.push(small);
        let s = self.t.var(0)?;
        let is = self.reason(&why, &line.scope, s)?;
        let is = self.t.leave(is)?;
        let code = self.t.call("never", &[dest.ways, ts])?;
        let proof = self.call_read("read_other", &[], &[p, dest.ways, ts, env, r, b, is, no])?;
        self.done(code, proof, x, dest).map(Some)
    }

    /// Which further arguments of a match say what the matched value is. Others
    /// may not depend on it.
    fn facts(&mut self, motive: Local, ty: Local, on: Local, extra: &[Src]) -> Result<Vec<bool>> {
        self.t.ctx.push(ty);
        let (m, c) = (self.t.shift(motive, 1)?, self.t.var(0)?);
        let mut rest = self.t.apply(m, &[c])?;
        let mut out = vec![];
        for x in extra {
            rest = self.t.whnf(rest)?;
            let N::Pi(dom, cod) = self.t.el.a.get(rest) else { return Err(err("`read`: a match has too many arguments")) };
            let term = self.t.term(x)?;
            let fact = self.t.el.a.depends_on(dom, 0, 0)?;
            if fact {
                let dom = self.t.whnf(dom)?;
                let good = match self.t.el.a.get(dom) {
                    N::Id(_, a, b) => b == c && !self.t.el.a.depends_on(a, 0, 0)?,
                    _ => false,
                };
                // `Refl()` has the type `a == on`, so these are the same without comparing them.
                let proof = self.t.whnf(term)?;
                if !good || !matches!(self.t.el.a.get(proof), N::Refl(..)) {
                    self.t.ctx.pop();
                    return self.refuse(on, "the arms of this match are given something whose type depends on it, other than what it is equal to")
                }
            }
            out.push(fact);
            rest = self.t.sub(cod, term)?;
        }
        self.t.ctx.pop();
        Ok(out)
    }

    /// A field, and where its parts are if it is there at run time.
    fn field_value(&mut self, f: &Src, ty: Local, line: &mut Line) -> Result<(Local, Vec<(usize, Ty)>)> {
        if !self.runs(ty)? { return Ok((self.t.term(f)?, vec![])) }
        let held = self.value(&Exp { head: f.clone(), args: vec![] }, ty, line)?;
        Ok((self.held(held.term)?, held.at))
    }

    /// The thing `t`, taken out of what was lent.
    fn thing_of(&mut self, f: &Src, t: Ty, line: &mut Line) -> Result<(Local, Vec<(usize, Ty)>)> {
        match self.view(Exp { head: f.clone(), args: vec![] }, line)? {
            View::Held(held) if held.at.len() == 1 && held.at[0].1 == t => Ok((self.held(held.term)?, held.at)),
            other => { let x = self.view_term(&other)?; self.refuse(x, "what a program is lent can only come from outside") }
        }
    }

    /// A constructor with its run-time fields in scope.
    fn made(&mut self, id: u32, ls: u32, head: Local, params: Vec<Local>, fields: &[Src], line: &mut Line) -> Result<(Local, Vec<(usize, Ty)>)> {
        let family = self.t.put(N::Global(self.t.el.module.built_by(id).unwrap(), ls))?;
        let family = self.t.apply(family, &params)?;
        let mut lent = self.lent(family)?;
        let (mut x, mut at, mut inputs) = (self.t.apply(head, &params)?, vec![], params);
        for f in fields {
            let rest = self.t.el.a.fields(self.t.el.module, id, ls, &inputs)?;
            let N::Pi(dom, _) = self.t.el.a.get(rest) else { return Err(err("missing field")) };
            let dom = self.t.copy(dom)?;
            let (arg, more) = match lent.take() { Some(t) => self.thing_of(f, t, line)?, None => self.field_value(f, dom, line)? };
            at.extend(more);
            x = self.t.apply(x, &[arg])?;
            inputs.push(arg);
        }
        Ok((x, at))
    }

    /// `Loop::run(l, start)`. The body is read once, for any state.
    fn repeat(&mut self, s: Local, r: Local, l: Src, start: Src, line: &mut Line, dest: &Dest) -> Result<Read> {
        let (us, put) = self.put_all(s)?;
        let mut first = self.value(&Exp { head: start, args: vec![] }, s, line)?;
        first.at = self.hand_on(&first.at, line)?;
        let View::Make { head, params, fields } = self.view(Exp { head: l, args: vec![] }, line)? else {
            let x = self.held(first.term)?;
            return self.refuse(x, "the body of the loop that starts here isn't written out")
        };
        let measure = self.t.term(&fields[0])?;
        let measure = self.t.name(measure)?;
        // One pass, from any state.
        let mark = self.log.len();
        self.t.ctx.push(s);
        let state = self.t.var(0)?;
        let s1 = self.t.shift(s, 1)?;
        let mut scope = line.scope.clone();
        let mut at = vec![];
        for (x, t) in self.parts(s1, state)? { at.push((scope.size, t)); scope = self.grow(&scope, t, x)?; }
        self.hold(state, s1, &at)?;
        self.has_facts(state, s1, &mut scope)?;
        let done = self.inner(dest, std::slice::from_ref(&us))?;
        let (r1, m) = (self.t.shift(r, 1)?, self.t.at(measure)?);
        let pass = self.t.call("Pass", &[s1, r1, m, state])?;
        self.t.ctx.push(pass);
        let (values, ways) = (self.t.vals(&us)?, self.t.left(dest.ways)?);
        let (s2, r2, put2, m, state2, x) = (self.t.shift(s, 2)?, self.t.shift(r, 2)?, self.t.shift(put, 2)?, self.t.at(measure)?, self.t.var(1)?, self.t.var(0)?);
        let out = self.t.at(dest.out)?;
        let turn = self.t.call("turn", &[s2, r2, values, ways, m, state2, put2, out, x])?;
        let turn = self.t.leave(turn)?;
        let to = To::Turn { again: 0, state: self.t.name(s1)?, done: Rc::new(done) };
        let mut outs = vec![us.clone()];
        outs.extend(dest.outs.iter().cloned());
        let turning = self.dest_of(outs, to, turn)?;
        let step = Exp { head: fields[1].clone(), args: vec![self.t.src(state)] };
        let outside = std::mem::replace(&mut self.outside, line.scope.size);
        let body = self.tail(step, pass, scope, &turning)?;
        self.outside = outside;
        let (h, v) = (self.t.at(body.proof)?, self.t.at(body.value)?);
        let (h, v) = (self.t.leave(h)?, self.t.lam(s, v)?);
        self.forget(mark);
        let m = self.t.at(measure)?;
        let l = self.t.apply(head, &params)?;
        let l = self.t.apply(l, &[m, v])?;
        let l = self.t.name(l)?;
        let l = self.t.at(l)?;
        let from = self.held(first.term)?;
        let value = self.t.call("Loop::run", &[s, r, l, from])?;
        let (p, ts, env, us_, out) = (self.program()?, line.scope.ts, self.t.at(line.scope.env)?, self.t.tys(&us)?, self.t.at(dest.out)?);
        let places = self.t.places(ts, &first.at)?;
        let vs: Vec<_> = self.parts(s, from)?.into_iter().map(|p| p.0).collect();
        let is = self.t.has_all(ts, env, &first.at, &vs)?;
        let code = self.t.call("Code::repeat", &[dest.ways, ts, us_, places, body.code])?;
        let proof = self.call_read("read_loop", &[s, r], &[p, dest.ways, ts, us_, places, body.code, env, l, put, out, from, is, h])?;
        self.done(code, proof, value, dest)
    }

    /// `match e { … }`, where the code for `e` leaves in one of several ways.
    fn split(&mut self, cases: Cases, ty: Local, line: &mut Line, dest: &Dest) -> Result<Read> {
        let on_ty = self.scrutinee(cases.motive)?;
        let Some((on_ty, ctors)) = self.choice(on_ty)? else {
            let x = self.view_term(&cases.on)?;
            return self.refuse(x, "there is no form for a match on this type")
        };
        let n = ctors.len();
        // A call giving (choice, state) hands back the updated arguments
        // on every way. The match still sees just the first projection.
        let (source, paired) = match cases.on {
            View::Run(_, Run::Cases(proj)) if proj.arms.is_empty() && proj.family == self.t.id("Pair")
                && matches!(proj.on, View::Run(_, Run::Call { .. } | Run::Loop { .. } | Run::Same(..))) => {
                let ty = self.scrutinee(proj.motive)?;
                let Some((a, b)) = self.paired_choice(ty)? else { return Err(err("expected a paired choice")) };
                (proj.on, Some((ty, a, b)))
            }
            on => (on, None),
        };
        let source_key = match &source { View::Run(key, _) => Some(*key), _ => None };
        let mut new: Vec<_> = ctors.iter().map(|c| c.2.clone()).collect();
        if let Some((_, _, b)) = paired {
            let rest = self.parts_types(b)?;
            for way in &mut new { way.extend_from_slice(&rest); }
        }
        let mut outs = new.clone();
        outs.extend(dest.outs.iter().cloned());
        // Read what is matched on. It leaves to a label for each constructor.
        let ways = self.t.ways(outs.iter())?;
        let left = self.t.left(ways)?;
        let (source_ty, out) = if let Some((ty, a, b)) = paired {
            (ty, self.paired_out(ty, a, b, &outs)?)
        } else {
            let out = self.by_choice(on_ty, left, &ctors, |me, k, fields| {
                let xs = me.handed(&ctors[k].1, fields, fields.len())?;
                let xs = me.t.tuple(&new[k], &xs)?;
                me.leaving(&outs, k, xs)
            })?;
            (on_ty, out)
        };
        let to = self.dest_of(outs.clone(), To::Each((0..n).collect::<Vec<_>>().into()), out)?;
        let used = self.used.len();
        let first = self.tail_of(source, source_ty, line.scope.clone(), &to)?;
        self.gone_since(used, &line.scope);
        let mut on = self.t.at(first.value)?;
        let mut state = vec![];
        let mut updated = None;
        if let Some((_, a, b)) = paired {
            let rest = self.t.call("Pair::snd", &[a, b, on])?;
            state = self.parts(b, rest)?;
            updated = Some((b, rest, on));
            on = self.t.call("Pair::fst", &[a, b, on])?;
        }
        let facts = self.facts(cases.motive, on_ty, on, &cases.extra)?;
        // Read the arms, each with the fields of its constructor in scope.
        let mut arms = vec![];
        let mut minors = vec![];
        for (k, (ctor, domains, _)) in ctors.iter().enumerate() {
            let mark = self.log.len();
            let mut scope = line.scope.clone();
            let mut made = *ctor;
            for &a in domains {
                self.t.ctx.push(a);
                let (x, a) = (self.t.var(0)?, self.t.shift(a, 1)?);
                made = self.t.shift(made, 1)?;
                made = self.t.apply(made, &[x])?;
                let mut at = vec![];
                for (x, t) in self.parts(a, x)? { at.push((scope.size, t)); scope = self.grow(&scope, t, x)?; }
                if !at.is_empty() { self.hold(x, a, &at)?; }
                self.has_facts(x, a, &mut scope)?;
            }
            if let Some((b, rest, pair)) = updated {
                let mut at = vec![];
                for &(part, t) in &state {
                    let part = self.t.shift(part, domains.len())?;
                    at.push((scope.size, t));
                    scope = self.grow(&scope, t, part)?;
                }
                let b = self.t.shift(b, domains.len())?;
                let rest = self.t.shift(rest, domains.len())?;
                // Remember the call itself under its original spelling too.
                // Reading its second projection must not issue a second call.
                let pair = self.t.shift(pair, domains.len())?;
                let ty = self.t.shift(source_ty, domains.len())?;
                let held = self.hold(pair, ty, &at)?;
                if let Some(key) = source_key { self.note(key, held); }
                self.hold(rest, b, &at)?;
                self.has_facts(rest, b, &mut scope)?;
            }
            let (on, on_ty) = (self.t.shift(on, domains.len())?, self.t.shift(on_ty, domains.len())?);
            let fact = self.t.put(N::Id(on_ty, on, made))?;
            self.t.ctx.push(fact);
            let mut args = vec![];
            for i in (0..domains.len()).rev() { let x = self.t.var(i + 1)?; args.push(self.t.src(x)); }
            let q = self.t.var(0)?;
            for (x, &fact) in cases.extra.iter().zip(&facts) { args.push(if fact { self.t.src(q) } else { x.clone() }); }
            let to = self.inner(dest, &new[k + 1..])?;
            let ty = self.t.shift(ty, domains.len() + 1)?;
            let read = self.tail(Exp { head: cases.arms[k].clone(), args }, ty, scope, &to)?;
            self.forget(mark);
            let value = self.t.at(read.value)?;
            let minor = match facts[..] {
                [] => self.t.without(value)?,
                _ => self.t.lam(fact, value)?,
            };
            self.t.ctx.pop();
            let mut minor = minor;
            for _ in domains { minor = self.t.leave(minor)?; }
            minors.push(if facts.len() > 1 || facts == [false] { self.t.term(&cases.arms[k])? } else { minor });
            arms.push(read);
        }
        let mut value = self.t.apply(cases.head, &minors)?;
        value = self.t.apply(value, &[on])?;
        for x in &cases.extra { let x = self.t.term(x)?; value = self.t.apply(value, &[x])?; }
        // `x(k)` is what the code leaves with once the first `k` are dealt with.
        let on_named = on;
        let mut steps = vec![];
        for k in 0..=n {
            let ways = self.t.ways(outs[k..].iter())?;
            let left = self.t.left(ways)?;
            // (e: T) → on == e → Left(…)
            self.t.ctx.push(on_ty);
            let (on1, ty1, e) = (self.t.shift(on_named, 1)?, self.t.shift(on_ty, 1)?, self.t.var(0)?);
            let fact = self.t.put(N::Id(ty1, on1, e))?;
            if k == 0 || k == n {
                // Before and after, it is written as the code's own proof and
                // the whole match have it.
                self.t.ctx.push(fact);
                let (e, q) = (self.t.var(1)?, self.t.var(0)?);
                let x = if k == 0 {
                    let v = if let Some((b, rest, _)) = updated {
                        let (a, b, rest) = (self.t.shift(on_ty, 2)?, self.t.shift(b, 2)?, self.t.shift(rest, 2)?);
                        self.t.call("Pair::mk", &[a, b, e, rest])?
                    } else { e };
                    self.out(&to, v)?
                } else {
                    let mut x = self.t.shift(cases.head, 2)?;
                    for &m in &minors { let m = self.t.shift(m, 2)?; x = self.t.apply(x, &[m])?; }
                    x = self.t.apply(x, &[e])?;
                    for (y, &fact) in cases.extra.iter().zip(&facts) {
                        let y = if fact { q } else { self.t.term(y)? };
                        x = self.t.apply(x, &[y])?;
                    }
                    self.out(dest, x)?
                };
                let x = self.t.leave(x)?;
                let x = self.t.leave(x)?;
                steps.push((self.t.name(x)?, ways, left));
                continue
            }
            self.t.ctx.pop();
            let motive = self.t.put(N::Pi(fact, left))?;
            let motive = self.t.lam(on_ty, motive)?;
            let mut x = self.recursor_of(on_ty, motive)?;
            for (j, (ctor, domains, _)) in ctors.iter().enumerate() {
                let fact = self.enter_arm(*ctor, domains, on_named, on_ty)?;
                self.t.ctx.push(fact);
                let m = domains.len();
                let fields = (0..m).rev().map(|i| self.t.var(i + 1)).collect::<Result<Vec<_>>>()?;
                let body = if j < k {
                    let v = self.t.at(arms[j].value)?;
                    let to = self.inner(dest, &new[k..])?;
                    self.out(&to, v)?
                } else {
                    let xs = self.carried(&fields, domains, m + 1, &state)?;
                    let xs = self.t.tuple(&new[j], &xs)?;
                    self.leaving(&outs[k..], j - k, xs)?
                };
                let mut body = self.t.leave(body)?;
                for _ in domains { body = self.t.leave(body)?; }
                x = self.t.apply(x, &[body])?;
            }
            steps.push((self.t.name(x)?, ways, left));
        }
        let fenv_opt = if self.foreign_mode { Some(self.foreign_env()?) } else { None };
        let (p, ts, env) = (self.program()?, line.scope.ts, self.t.at(line.scope.env)?);
        let same = self.t.refl(on_ty, on)?;
        let mut code = first.code;
        let mut proof = self.t.at(first.proof)?;
        for k in 0..n {
            let (us, ways, left) = (self.t.tys(&new[k])?, steps[k + 1].1, steps[k + 1].2);
            let (x, y) = (self.t.at(steps[k].0)?, self.t.at(steps[k + 1].0)?);
            let (x0, y0) = (self.t.apply(x, &[on, same])?, self.t.apply(y, &[on, same])?);
            // What is left to do, whichever constructor it is.
            let goal = |me: &mut Self, by: usize, x: Local, y: Local| -> Result<Local> {
                let (vals, p, env) = (me.t.vals(&new[k])?, me.t.shift(p, by)?, me.t.shift(env, by)?);
                let (p, env, y1) = (me.t.shift(p, 1)?, me.t.shift(env, 1)?, me.t.shift(y, 1)?);
                let v = me.t.var(0)?;
                let more = me.t.push_all(us, ts)?;
                let env = me.t.call("push_vals", &[us, ts, env, v])?;
                let then = match fenv_opt {
                    Some(fenv) => {
                        let fenv = me.t.shift(fenv, by + 1)?;
                        me.t.call("ReadsOn", &[fenv, p, ways, more, arms[k].code, env, y1])?
                    }
                    None => me.t.call("Reads", &[p, ways, more, arms[k].code, env, y1])?,
                };
                let then = me.t.lam(vals, then)?;
                me.t.call("After", &[vals, left, x, then, y])
            };
            self.t.ctx.push(on_ty);
            let (on1, ty1, e) = (self.t.shift(on, 1)?, self.t.shift(on_ty, 1)?, self.t.var(0)?);
            let fact = self.t.put(N::Id(ty1, on1, e))?;
            self.t.ctx.push(fact);
            let (e, q) = (self.t.var(1)?, self.t.var(0)?);
            let (xs, ys) = (self.t.shift(x, 2)?, self.t.shift(y, 2)?);
            let (xe, ye) = (self.t.apply(xs, &[e, q])?, self.t.apply(ys, &[e, q])?);
            let body = goal(self, 2, xe, ye)?;
            self.t.ctx.pop();
            let motive = self.t.put(N::Pi(fact, body))?;
            let motive = self.t.leave(motive)?;
            let mut after = self.recursor_of(on_ty, motive)?;
            for (j, (ctor, domains, _)) in ctors.iter().enumerate() {
                let fact = self.enter_arm(*ctor, domains, on, on_ty)?;
                self.t.ctx.push(fact);
                let body = if j == k { self.t.at(arms[k].proof)? } else {
                    let m = domains.len();
                    let mut e = self.t.shift(*ctor, m + 1)?;
                    for i in (0..m).rev() { let x = self.t.var(i + 1)?; e = self.t.apply(e, &[x])?; }
                    let (q, y) = (self.t.var(0)?, self.t.shift(y, m + 1)?);
                    let y = self.t.apply(y, &[e, q])?;
                    self.t.refl(left, y)?
                };
                let mut body = self.t.leave(body)?;
                for _ in domains { body = self.t.leave(body)?; }
                after = self.t.apply(after, &[body])?;
            }
            after = self.t.apply(after, &[on, same])?;
            proof = self.call_read("read_split", &[], &[p, ways, ts, us, code, arms[k].code, env, x0, y0, proof, after])?;
            let named = self.t.name(proof)?;
            proof = self.t.at(named)?;
            code = self.t.call("Code::block", &[ways, ts, us, code, arms[k].code])?;
        }
        self.done(code, proof, value, dest)
    }

    /// Enter the fields of a constructor. Gives the type of `on == ctor(…)`.
    fn enter_arm(&mut self, ctor: Local, domains: &[Local], on: Local, on_ty: Local) -> Result<Local> {
        let mut made = ctor;
        for &a in domains {
            self.t.ctx.push(a);
            let x = self.t.var(0)?;
            made = self.t.shift(made, 1)?;
            made = self.t.apply(made, &[x])?;
        }
        let (on, on_ty) = (self.t.shift(on, domains.len())?, self.t.shift(on_ty, domains.len())?);
        self.t.put(N::Id(on_ty, on, made))
    }

    fn scrutinee(&mut self, motive: Local) -> Result<Local> {
        let motive = self.t.whnf(motive)?;
        let N::Lam(ty, _) = self.t.el.a.get(motive) else { return Err(err("`read`: a match without a written motive")) };
        Ok(ty)
    }

    fn recursor_of(&mut self, ty: Local, motive: Local) -> Result<Local> {
        let (N::Global(id, ls), params) = self.t.el.a.head_args(ty) else { unreachable!() };
        let rec = self.recursor(id, ls, &params)?;
        self.t.apply(rec, &[motive])
    }
}
