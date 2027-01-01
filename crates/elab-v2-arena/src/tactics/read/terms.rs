//! Terms, contexts and scopes for the reader.
//!
//! Every value, scope and proof that the reader makes is a closed function of
//! the context it is made in. The kernel infers the type of a closed term once,
//! so a later mention costs a few steps, however large the term is.
use super::*;

/// The library's names, by the module that declares them.
const PLACES: Listed = &[
    ("std::data::list::skew", &["SkewTree::leaf", "SkewTree::node", "SkewSpine::nil", "SkewSpine::cons"]),
    ("native::table", &["Table::empty", "Table::of_list", "Table::push_all"]),
    ("native::value", &["Width::w8", "Width::w16", "Width::w32", "Width::w64", "Ty", "Ty::word", "Ty::bit", "Ty::buffer", "Ty::thing", "Ty::lanes", "Ty::owning", "LaneTy::word", "LaneTy::bit", "Val", "Value", "Value::mk", "Vals", "bits"]),
    ("native::owning::things", &["Owning::Kind::block", "Owning::Kind::disk_pool", "Owning::Kind::channel", "Owning::Item::word", "Owning::Item::channel", "Owning::Item::beside"]),
    ("native::owning::op", &["Owning::block_ty", "Owning::Op::write_block", "Owning::Op::clear_block"]),
    ("native::outside", &["Lent::output", "Lent::errors", "Lent::input", "Lent::disk", "Lent::memory"]),
    ("native::scope", &["Place", "Places", "Place::mk", "Env", "no_values", "push_vals"]),
    ("native::op", &["Op::word", "Op::flag", "Op::data", "Op::compare", "Op::logic", "Op::invert", "Op::known", "Op::owning", "Op::lanes", "LaneOp::gather_lanes", "Logic::or", "Logic::and", "gives"]),
    ("native::code", &["In::here", "In::there", "Left", "route", "Routine::mk", "Code::jump", "Code::set", "Code::branch", "Code::block",
        "Code::repeat", "Code::call", "Routine::params", "Routine::ways", "After"]),
    ("native::program", &["turn", "Program", "Returns", "smaller_below", "Foreign", "Foreign::empty", "ReturnsOn", "returns_in_foreign"]),
    ("std::core::loop", &["Loop", "Loop::mk", "Loop::run", "below_next", "descend", "Pass", "Again", "Done", "Lower", "Lower::mk"]),
    ("native::read", &["small", "small_all", "small_held", "has_more", "Small", "Reads", "Computes", "read_jump", "read_set", "read_block", "read_split", "or_shared", "shared", "read_shared",
        "read_if", "read_loop", "read_call", "read_same", "computes_same", "step_same", "with_small", "never", "read_never", "read_other",
        "whole_one", "whole_node", "whole_none", "whole_more", "filled", "alike_one", "alike_node", "alike_none", "alike_more", "valued",
        "small_left_of_plain", "small_of_len_eq", "ForeignSpec", "ForeignSpec::mk", "ForeignEnv", "ForeignEnv::fe", "ReadsOn", "read_jump_on", "read_set_on",
        "read_block_on", "read_split_on", "read_shared_on", "read_if_on", "read_loop_on", "read_call_on", "read_same_on", "with_small_on",
        "read_never_on", "read_other_on"]),
    ("native::native", &["NativeCode", "NativeCode::mk", "LinkedCode", "LinkedCode::found", "LinkedCode::needs", "Passing", "Passing::takes", "Passing::knows", "Passing::gives", "Implements", "native_right",
        "HasForeign", "HasForeign::mk", "has_foreign_returns", "NativeCodeOn", "NativeCodeOn::mk", "LinkedCodeOn", "LinkedCodeOn::found", "LinkedCodeOn::needs", "native_on_right"]),
    ("native::sums", &["Sum", "Sum::word", "Sum::number", "Sum::plus", "Sum::times", "Sum::timed", "Sum::can_test", "Sum::direct", "Sum::total"]),
    ("std::num::nat", &["sub"]),
    ("native::forms", &["Form::word", "Form::flag", "Form::data", "Form::limit", "Form::widened", "Form::match_from", "Form::match_first", "proved"]),
    ("std::core::pair", &["Pair", "Pair::mk", "Pair::fst", "Pair::snd"]),
    ("std::data::lanes::core", &["Lanes", "Lanes::all", "Lanes::each", "Lanes::both", "Lanes::together"]),
    ("std::data::lanes::apart", &["Lanes::apart::same_one", "Lanes::apart::first_of_two", "Lanes::apart::second_of_two", "Lanes::apart::known_of_one", "Lanes::apart::known_of_two",
        "Lanes::apart::named_one", "Lanes::apart::named_two", "Lanes::apart::chosen_one", "Lanes::apart::chosen_two",
        "Lanes::apart::one_of_one", "Lanes::apart::two_of_one", "Lanes::apart::one_of_two", "Lanes::apart::two_of_two",
        "Lanes::apart::each_alone", "Lanes::apart::both_alone", "Lanes::apart::together_alone"]),
    ("native::lanes_forms", &["Form::lanes::made", "Form::answers::made", "Form::answers::all"]),
];

/// Optional `native::slots` helpers for 1-word-struct `Slots<A, n>` lowering.
const SLOTS_UNWRAP: Listed = &[
    ("native::slots", &["unwrap_block", "unwrap_slot_get"]),
];

/// Optional `native::channels` helpers for `(u64, FileChannel)` struct `Slots<A, n>` lowering.
const CHANNELS_UNWRAP: Listed = &[
    ("native::channels", &["unwrap_ch_block", "unwrap_ch_take"]),
];

/// The names for a goal `Guard(…)` or `GuardOn(…)`. Without them there is no such goal.
const GUARD: Listed = &[
    ("native::guard", &["GuardCode", "GuardCode::mk", "GuardCodeOn", "GuardCodeOn::mk", "all_yes", "first_yes", "later_yes", "not_yes"]),
    ("std::core::bool", &["Bool::and", "Decide::bit_of", "Decide::bit_true"]),
    ("std::core::logic", &["Exists", "Exists::mk"]),
];

/// What the reader uses of the standard library.
const BASICS: &[&str] = &["Bool", "List", "BitVec", "BitVec::to_nat", "BitVec::of_nat", "BitVec::eq_bit", "false_elim", "impossible_tf", "impossible_ft", "Or", "Option", "Some", "List::len", "List::drop"];

/// The full name of one of them. The compiler's own library has its names in
/// `Native`, where they aren't in the way of a file that imports it.
fn full(module: &str, name: &str) -> String {
    let scope = if module.starts_with("native::optimize::") { "Native::Optimize::" } else if module.starts_with("native::") { "Native::" } else { "" };
    format!("{module}::{scope}{name}")
}

impl crate::Module {
    /// The names that `read` looks up in any use, to load them from the start.
    pub fn read_names() -> impl Iterator<Item = String> { names(PLACES).chain(names(SLOTS_UNWRAP)).chain(names(CHANNELS_UNWRAP)).chain(names(GUARD)).chain(BASICS.iter().map(|&name| name.to_owned())) }
}

/// Library names by the module that declares them.
pub(super) type Listed = &'static [(&'static str, &'static [&'static str])];

pub(super) fn names(places: Listed) -> impl Iterator<Item = String> {
    // Constructors and fields come with their type.
    places.iter().flat_map(|&(module, names)| names.iter().flat_map(move |name| {
        [Some(*name), name.rsplit_once("::").map(|n| n.0)].into_iter().flatten().map(move |name| full(module, name))
    }))
}

/// A source term, and what the variables of its enclosing binders stand for.
/// The others belong to the context, whose size was `level`.
#[derive(Clone)]
pub(super) struct Src { pub x: Local, pub env: Env, pub level: usize, pub of: Of }
/// The function that a source term was written in, and the spot that used that
/// one, for messages. Terms that the reader made have none.
pub(super) type Of = Option<Rc<Used>>;
pub(super) struct Used { pub id: u32, pub by: Option<Rc<Spot>> }
/// An expression of a definition, and what was gone through in the same function
/// before it. Without a function it is a term that the reader made.
pub(super) struct Spot { pub of: Of, pub at: Local, pub env: Env, pub up: Option<Rc<Spot>> }
pub(super) type Env = Option<Rc<Link>>;
pub(super) struct Link { value: (Local, usize), up: Env, len: usize }

/// A source term applied to arguments.
#[derive(Clone)]
pub(super) struct Exp { pub head: Src, pub args: Vec<Src> }

/// A term of the context, as a closed function of its first `level` entries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct Fun { pub f: Local, pub level: usize }

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Ty { Word(Width), Bit, Buffer(Width), Thing(Lent), Lanes(u64, Width), Answers(u64), Block(Width), DiskPool, Channel, ChBlock }
/// Something of the outside world that a program is lent. It takes no register, and its type
/// says which one it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Lent { Output, Errors, Input, Disk, Memory }

impl Ty {
    /// Lanes of words, or of the bits that comparing these gives.
    pub fn has_lanes(self) -> bool { matches!(self, Self::Lanes(..) | Self::Answers(_)) }

    /// A block of one's own. There is only one of it, and who changes it or gets it has it from then on.
    pub fn is_block(self) -> bool { matches!(self, Self::Block(_) | Self::ChBlock) }

    /// Values that cannot be synthesized as dummy defaults for unused constructors of a `Kept` sum.
    pub fn is_uninhabited_in_sum(self) -> bool { matches!(self, Self::Thing(_) | Self::Block(_) | Self::DiskPool | Self::Channel | Self::ChBlock) }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Width { W8, W16, W32, W64 }

impl Width {
    pub const ALL: [Self; 4] = [Self::W8, Self::W16, Self::W32, Self::W64];
    pub fn bits(self) -> u64 { 8 << self as u32 }
    pub(super) fn name(self) -> &'static str { ["Width::w8", "Width::w16", "Width::w32", "Width::w64"][self as usize] }
}

/// Types and values, with the proofs that no place is empty and that the values
/// have these types.
#[derive(Clone, Copy)]
struct Tree { size: usize, ty: Local, whole: Local, value: Fun, alike: Fun }

/// What is in scope at a point of the code: the types as a closed term, and the
/// values. Both hold their tables in full, as `lib/native/table.hthr` lays them
/// out, so that the kernel finds an entry without adding them all again. No
/// scope has the one before it in it, or the last one would nest as deep as the
/// code is long. They share their trees.
#[derive(Clone)]
pub(super) struct Scope { pub size: usize, trees: Vec<Tree>, pub ts: Local, pub env: Fun, pub facts: Facts }

pub(super) struct Terms<'e, 'a, 'b> {
    pub el: &'e mut Elab<'a, 'b>,
    pub d: usize,
    /// The types of the context, each over the ones before it.
    pub ctx: Vec<Local>,
    /// Where the parameters of the function are in it, for messages.
    pub parameters: (usize, usize),
    /// Their names, if the function is in this file.
    pub names: Vec<String>,
    nodes: HashMap<N, Local>,
    copies: HashMap<Local, Local>,
    /// Functions without one of their parameters.
    dropped: HashMap<(Local, usize), Local>,
    shifts: HashMap<(Local, u32), Local>,
    weights: HashMap<Local, u32>,
    /// What `least`, `lower` and `term` found. An expression has a copy of each
    /// `let` before it in it, so to go over all of it at every use would take
    /// time with the square of the length of the code.
    innermost: HashMap<(Local, u32), Option<u32>>,
    /// What `bare` found.
    bares: HashMap<Local, Local>,
    lowered: HashMap<(Local, u32, u32), Local>,
    terms: HashMap<(Local, *const Link, usize, usize, usize), Local>,
    /// The environments that `terms` has addresses of.
    kept: Vec<Rc<Link>>,
    globals: HashMap<&'static str, u32>,
    /// One list for each row of universes, as they are written and as they are.
    lists: HashMap<u32, u32>,
    rows: HashMap<Vec<k::LevelExpr>, u32>,
}

impl<'e, 'a, 'b> Terms<'e, 'a, 'b> {
    pub fn new(el: &'e mut Elab<'a, 'b>, d: usize) -> Result<Self> {
        let mut t = Self { el, d, ctx: vec![], parameters: (0, 0), names: vec![], nodes: HashMap::default(), copies: HashMap::default(), shifts: HashMap::default(), weights: HashMap::default(),
            innermost: HashMap::default(), bares: HashMap::default(), lowered: HashMap::default(), terms: HashMap::default(), kept: vec![], dropped: HashMap::default(), globals: HashMap::default(), lists: HashMap::default(), rows: HashMap::default() };
        // A file may do without the module of `Guard`, `native::slots`, or `native::channels`.
        t.also(&GUARD[..1]);
        t.also(SLOTS_UNWRAP);
        t.also(CHANNELS_UNWRAP);
        let missing = [PLACES, &GUARD[1..]].map(|places| t.also(places));
        if let Some(name) = missing.into_iter().flatten().next() { return Err(err(format!("`read` needs `import native::forms;` (there is no `{name}`)"))) }
        Ok(t)
    }

    /// Look up more names, and say which is missing.
    pub fn also(&mut self, places: Listed) -> Option<String> {
        // Ask for everything before giving up. A compact import loads what was
        // missing and tries again.
        let mut missing = None;
        for &(module, names) in places {
            for &name in names {
                let found = self.el.module.lookup_unscoped(&full(module, name)).or_else(|| {
                    let (owner, part) = name.rsplit_once("::")?;
                    let owner = self.el.module.lookup_unscoped(&full(module, owner))?;
                    let family = self.el.module.families.get(&owner)?;
                    family.named_constructor(part)
                        .or_else(|| family.projections.iter().position(|p| p.rsplit("::").next() == Some(part)).map(|i| owner + 2 + i as u32))
                });
                match found {
                    Some(id) => { self.globals.insert(name, id); }
                    None => { missing.get_or_insert_with(|| full(module, name)); }
                }
            }
        }
        missing
    }

    // Terms. Equal ones have equal ids.

    pub fn put(&mut self, node: N) -> Result<Local> {
        let node = match node {
            N::Global(id, ls) if ls != 0 => N::Global(id, self.universes(ls)?),
            N::Rec(id, ls) if ls != 0 => N::Rec(id, self.universes(ls)?),
            node => node,
        };
        if let Some(&x) = self.nodes.get(&node) { return Ok(x) }
        let x = self.el.a.put(node)?;
        self.nodes.insert(node, x);
        self.copies.insert(x, x);
        Ok(x)
    }

    fn universes(&mut self, ls: u32) -> Result<u32> {
        if let Some(&known) = self.lists.get(&ls) { return Ok(known) }
        // One that was found out while the goal was read is written as a variable still.
        let row = self.el.a.levels.args(ls).to_vec().into_iter().map(|l| self.el.a.levels.resolve(l)).collect::<Result<Vec<_>>>()?;
        let one = *self.rows.entry(row).or_insert(ls);
        self.lists.insert(ls, one);
        Ok(one)
    }

    pub fn copy(&mut self, x: Local) -> Result<Local> {
        if let Some(&y) = self.copies.get(&x) { return Ok(y) }
        self.el.a.tick(0)?;
        let node = self.el.a.get(x).map(|y, _| self.copy(y))?;
        let y = self.put(node)?;
        self.copies.insert(x, y);
        Ok(y)
    }

    pub fn shift(&mut self, x: Local, by: usize) -> Result<Local> {
        if by == 0 || self.el.a.is_closed(x) { return Ok(x) }
        if let Some(&y) = self.shifts.get(&(x, by as u32)) { return Ok(y) }
        let y = self.el.a.shift(x, by as u32)?;
        let y = self.copy(y)?;
        self.shifts.insert((x, by as u32), y);
        Ok(y)
    }

    pub fn sub(&mut self, body: Local, x: Local) -> Result<Local> {
        let y = self.el.a.sub(body, x)?;
        self.copy(y)
    }

    pub fn var(&mut self, i: usize) -> Result<Local> { self.put(N::Var(i as u32)) }
    pub fn lam(&mut self, ty: Local, body: Local) -> Result<Local> { self.put(N::Lam(ty, body)) }
    pub fn number(&mut self, n: usize) -> Result<Local> { self.put(N::Lit(n as u64)) }

    pub fn apply(&mut self, mut f: Local, args: &[Local]) -> Result<Local> {
        for &x in args { f = self.put(N::App(f, x))?; }
        Ok(f)
    }

    pub fn id(&self, name: &'static str) -> u32 { *self.globals.get(name).unwrap_or_else(|| panic!("{name} isn't listed")) }

    pub fn optional(&self, name: &'static str) -> Option<u32> { self.globals.get(name).copied() }

    pub fn global(&mut self, name: &'static str) -> Result<Local> { self.global_id(self.id(name)) }

    pub fn global_id(&mut self, id: u32) -> Result<Local> {
        let zero = vec![0; self.el.module.arity(id).into()];
        let levels = self.el.a.levels.list(zero)?;
        self.put(N::Global(id, levels))
    }

    /// The types of `(x, y)` and its parts, if it is written like that.
    pub fn pair(&self, x: Local) -> Option<[Local; 4]> {
        let (N::Global(id, _), args) = self.el.a.head_args(x) else { return None };
        let family = self.el.module.library("std::core::pair", "Pair")?;
        if self.el.module.built_by(id) == Some(family) { args.try_into().ok() } else { None }
    }

    pub fn call(&mut self, name: &'static str, args: &[Local]) -> Result<Local> {
        let f = self.global(name)?;
        self.apply(f, args)
    }

    pub fn known(&mut self, name: &str) -> Result<u32> {
        self.el.module.known(name).ok_or_else(|| err(format!("`read` needs `{name}`")))
    }

    /// `Refl(…)` in a `Squash`, where the kernel has to work out that `x` is
    /// what it should be.
    pub fn plainly(&mut self, ty: Local, x: Local) -> Result<Local> {
        let (same, refl) = (self.put(N::Id(ty, x, x))?, self.refl(ty, x)?);
        self.put(N::MkSquash(same, refl))
    }

    pub fn refl(&mut self, ty: Local, x: Local) -> Result<Local> { self.put(N::Refl(ty, x)) }

    /// `x` without the innermost entry of the context, which it has no use for.
    /// The names in `x` are functions of all entries up to some point, so they
    /// get one parameter less, as if they had been given without that entry.
    pub fn without(&mut self, x: Local) -> Result<Local> { self.drop_var(x, 0, &mut HashMap::default()) }

    fn drop_var(&mut self, x: Local, i: u32, memo: &mut HashMap<(Local, u32), Local>) -> Result<Local> {
        if self.el.a.is_closed(x) { return self.copy(x) }
        if let Some(&y) = memo.get(&(x, i)) { return Ok(y) }
        self.el.a.tick(i as usize)?;
        let node = self.el.a.get(x);
        let y = match node {
            N::Var(j) if j == i => return Err(err("`read`: a value of an arm depends on a fact that the source doesn't have")),
            N::Var(j) => self.put(N::Var(if j > i { j - 1 } else { j }))?,
            N::App(..) => {
                let (mut f, mut args) = (x, vec![]);
                while let N::App(g, a) = self.el.a.get(f) { args.push(a); f = g; }
                args.reverse();
                if self.el.a.is_closed(f) && let Some(k) = args.iter().position(|&a| self.el.a.get(a) == N::Var(i)) {
                    args.remove(k);
                    f = self.drop_parameter(f, k)?;
                } else { f = self.drop_var(f, i, memo)?; }
                for a in args { let a = self.drop_var(a, i, memo)?; f = self.put(N::App(f, a))?; }
                f
            }
            node => {
                let node = node.map(|y, binds| self.drop_var(y, i + binds, memo))?;
                self.put(node)?
            }
        };
        memo.insert((x, i), y);
        Ok(y)
    }

    /// A closed function without parameter `k`.
    fn drop_parameter(&mut self, f: Local, k: usize) -> Result<Local> {
        if let Some(&g) = self.dropped.get(&(f, k)) { return Ok(g) }
        let (mut types, mut body) = (vec![], f);
        for _ in 0..=k {
            let N::Lam(ty, b) = self.el.a.get(body) else { return Err(err("`read`: a value of an arm depends on a fact that the source doesn't have")) };
            types.push(ty);
            body = b;
        }
        types.pop();
        let mut g = self.without(body)?;
        for ty in types.into_iter().rev() { g = self.lam(ty, g)?; }
        self.dropped.insert((f, k), g);
        Ok(g)
    }

    /// Something of type `ty`, from a proof of `Empty`.
    pub fn absurd(&mut self, ty: Local, h: Local) -> Result<Local> {
        let (empty, ty) = (self.put(N::Empty(0))?, self.shift(ty, 1)?);
        let motive = self.lam(empty, ty)?;
        self.put(N::ElimEmpty(motive, h))
    }

    // The context.

    pub fn level(&self) -> usize { self.ctx.len() }

    /// `body` as a function of the innermost entry of the context.
    pub fn leave(&mut self, body: Local) -> Result<Local> {
        let ty = self.ctx.pop().unwrap();
        self.lam(ty, body)
    }

    /// A closed function, applied to what it is a function of.
    pub fn at(&mut self, v: Fun) -> Result<Local> {
        let mut x = v.f;
        for i in 0..v.level {
            let arg = self.var(self.ctx.len() - 1 - i)?;
            x = self.put(N::App(x, arg))?;
        }
        Ok(x)
    }

    /// Whether the kernel can go over `x` again and again. Only what isn't
    /// closed counts.
    pub fn is_small(&mut self, x: Local) -> bool { self.weight(x) < 48 }

    fn weight(&mut self, x: Local) -> u32 {
        if self.el.a.is_closed(x) { return 0 }
        if let Some(&n) = self.weights.get(&x) { return n }
        let mut n = 1u32;
        let _ = self.el.a.get(x).map(|y, _| { n = n.saturating_add(self.weight(y)); Ok(y) });
        self.weights.insert(x, n);
        n
    }

    pub fn as_fun(&self, x: Local) -> Option<Fun> {
        let (mut f, mut args) = (x, vec![]);
        while let N::App(g, a) = self.el.a.get(f) { args.push(a); f = g; }
        args.reverse();
        (self.el.a.is_closed(f) && matches!(self.el.a.get(f), N::Lam(..)) && !args.is_empty() && args.len() <= self.ctx.len()
            && args.iter().enumerate().all(|(i, &a)| self.el.a.get(a) == N::Var((self.ctx.len() - 1 - i) as u32)))
            .then_some(Fun { f, level: args.len() })
    }

    /// The closed function that gives `x`. It is a function of no more of the
    /// context than it needs, so the same value gets the same one everywhere.
    pub fn name(&mut self, x: Local) -> Result<Fun> {
        if let Some(v) = self.as_fun(x) { return Ok(v) }
        let least = self.least(x, 0).map_or(self.ctx.len(), |i| i as usize);
        let level = self.ctx.len() - least;
        let mut f = if least == 0 { x } else { self.lower(x, least as u32, 0)? };
        for i in (0..level).rev() { f = self.lam(self.ctx[i], f)?; }
        Ok(Fun { f, level })
    }

    /// `x` without the parameters of the type that a field is of. In `s.slots` that is the `n` of
    /// `s: Slots<u64, n>`. `s` says which it is, and `room.to_nat()` in one place can be `8` in another.
    /// So this is no term of the source any more, but something to compare.
    pub fn bare(&mut self, x: Local) -> Result<Local> {
        if let Some(&y) = self.bares.get(&x) { return Ok(y) }
        let y = match self.el.a.get(x) {
            N::App(..) => {
                let (head, mut args) = self.el.a.head_args(x);
                let mut from = 0;
                if let N::Global(id, _) = head && let Some((of, _)) = self.el.module.observations.get(&id) {
                    from = self.el.module.modes.get(of).map_or(0, Vec::len).min(args.len());
                    let none = self.put(N::Triv(0))?;
                    args[..from].fill(none);
                }
                for arg in &mut args[from..] { *arg = self.bare(*arg)?; }
                let head = self.put(head)?;
                let head = self.bare(head)?;
                self.apply(head, &args)?
            }
            node => { let node = node.map(|y, _| self.bare(y))?; self.put(node)? }
        };
        self.bares.insert(x, y);
        Ok(y)
    }

    /// The innermost variable of the context that `x` mentions.
    fn least(&mut self, x: Local, under: u32) -> Option<u32> {
        if let Some(found) = self.el.a.least_free(x, under) { return found }
        if let Some(&i) = self.innermost.get(&(x, under)) { return i }
        let mut found: Option<u32> = None;
        match self.el.a.get(x) {
            N::Var(i) => found = i.checked_sub(under),
            node => {
                let mut kids = vec![];
                node.map(|y, binds| { kids.push((y, binds)); Ok(y) }).ok()?;
                for (y, binds) in kids {
                    if let Some(i) = self.least(y, under + binds) { found = Some(found.map_or(i, |j| j.min(i))); }
                }
            }
        }
        self.innermost.insert((x, under), found);
        found
    }

    pub fn lower(&mut self, x: Local, by: u32, under: u32) -> Result<Local> {
        if self.el.a.is_closed(x) { return self.copy(x) }
        if let Some(&y) = self.lowered.get(&(x, by, under)) { return Ok(y) }
        let node = match self.el.a.get(x) {
            N::Var(i) if i >= under => N::Var(i - by),
            node => node.map(|y, binds| self.lower(y, by, under + binds))?,
        };
        let y = self.put(node)?;
        self.lowered.insert((x, by, under), y);
        Ok(y)
    }

    // Source terms.

    /// A term of the present context as a source term.
    pub fn src(&self, x: Local) -> Src { Src { x, env: None, level: self.ctx.len(), of: None } }
    pub fn exp(&self, x: Local) -> Exp { Exp { head: self.src(x), args: vec![] } }

    /// The body of a binder, whose variable stands for `x`.
    pub fn bind(&self, s: &Src, body: Local, x: Local) -> Src {
        let len = s.env.as_ref().map_or(1, |e| e.len + 1);
        Src { x: body, env: Some(Rc::new(Link { value: (x, self.ctx.len()), up: s.env.clone(), len })), level: s.level, of: s.of.clone() }
    }

    /// Which binder of its function each variable of a source term belongs to,
    /// from the outside in.
    pub fn outside(&self, env: &Env) -> Vec<usize> {
        let (mut out, mut env) = (vec![], env);
        while let Some(e) = env { out.push(e.len - 1); env = &e.up; }
        out
    }

    pub fn child(&self, s: &Src, x: Local) -> Src { Src { x, ..s.clone() } }

    /// What a variable of a source term stands for.
    pub fn stands_for(&mut self, s: &Src, i: usize) -> Result<Local> {
        let len = s.env.as_ref().map_or(0, |e| e.len);
        if i >= len { return self.var(i - len + self.ctx.len() - s.level) }
        let mut e = s.env.as_ref().unwrap();
        for _ in 0..i { e = e.up.as_ref().unwrap(); }
        let (x, level) = e.value;
        self.shift(x, self.ctx.len() - level)
    }

    /// Whether the outermost variable of a source term stands for something that isn't
    /// closed. The others could, too.
    pub fn is_open(&self, s: &Src) -> bool {
        let Some(last) = self.el.a.loose(s.x).checked_sub(1) else { return false };
        let mut e = s.env.as_ref();
        for _ in 0..last { e = e.and_then(|e| e.up.as_ref()); }
        e.is_none_or(|e| !self.el.a.is_closed(e.value.0))
    }

    /// A source term as a term of the present context.
    pub fn term(&mut self, s: &Src) -> Result<Local> {
        if self.el.a.is_closed(s.x) || s.env.is_none() && s.level == self.ctx.len() { return self.copy(s.x) }
        let env = s.env.as_ref().map_or(std::ptr::null(), Rc::as_ptr);
        let count = self.terms.len();
        let y = self.term_at(s, s.x, env, 0)?;
        if self.terms.len() != count && let Some(env) = &s.env { self.kept.push(env.clone()); }
        Ok(y)
    }

    fn term_at(&mut self, s: &Src, x: Local, env: *const Link, under: usize) -> Result<Local> {
        if self.el.a.is_closed(x) { return self.copy(x) }
        let key = (x, env, s.level, self.ctx.len(), under);
        if let Some(&y) = self.terms.get(&key) { return Ok(y) }
        self.el.a.tick(under)?;
        let y = match self.el.a.get(x) {
            N::Var(i) if (i as usize) < under => self.var(i as usize)?,
            N::Var(i) => {
                let y = self.stands_for(s, i as usize - under)?;
                self.shift(y, under)?
            }
            node => {
                let node = node.map(|y, binds| self.term_at(s, y, env, under + binds as usize))?;
                self.put(node)?
            }
        };
        self.terms.insert(key, y);
        Ok(y)
    }

    pub fn whole(&mut self, e: &Exp) -> Result<Local> {
        let mut x = self.term(&e.head)?;
        for a in &e.args {
            let a = self.term(a)?;
            x = self.put(N::App(x, a))?;
        }
        Ok(x)
    }

    pub fn whnf(&mut self, x: Local) -> Result<Local> {
        let y = self.el.a.whnf(self.el.module, x, self.d)?;
        self.copy(y)
    }

    pub fn show(&mut self, x: Local) -> String { self.show_in(x, self.ctx.len()) }

    pub fn show_fun(&mut self, fun: Fun) -> String {
        let mut x = fun.f;
        for i in 0..fun.level {
            let Ok(arg) = self.var(fun.level - 1 - i) else { break };
            let Ok(app) = self.put(N::App(x, arg)) else { break };
            x = app;
        }
        self.show_in(x, fun.level)
    }

    fn show_in(&mut self, x: Local, level: usize) -> String {
        // Values with a name of their own are written out again.
        let y = self.written(x, &mut HashMap::default()).unwrap_or(x);
        let (before, count) = self.parameters;
        let names = (0..level).map(|at| match at.checked_sub(before) {
            Some(k) if k < count => self.names.get(k).cloned().unwrap_or_else(|| format!("arg{}", k + 1)),
            _ => format!("v{at}"),
        }).collect();
        self.el.format_named(y, names, 160)
    }

    /// A name is a function of the context. This is what it stands for, with names in it.
    pub fn without_name(&mut self, mut x: Local) -> Result<Local> {
        while let N::App(..) = self.el.a.get(x) {
            let next = self.el.a.beta(x)?;
            let next = self.copy(next)?;
            if next == x { break }
            x = next;
        }
        Ok(x)
    }

    pub fn written(&mut self, x: Local, memo: &mut HashMap<Local, Local>) -> Result<Local> {
        if let Some(&y) = memo.get(&x) { return Ok(y) }
        let mut y = self.without_name(x)?;
        let node = self.el.a.get(y).map(|z, _| self.written(z, memo))?;
        y = self.put(node)?;
        memo.insert(x, y);
        Ok(y)
    }

    // Types and values of the compiler's language.

    pub fn width(&mut self, w: Width) -> Result<Local> { self.global(w.name()) }

    pub fn ty(&mut self, t: Ty) -> Result<Local> {
        match t {
            Ty::Bit => self.global("Ty::bit"),
            Ty::Word(w) => { let w = self.width(w)?; self.call("Ty::word", &[w]) }
            Ty::Buffer(w) => { let w = self.width(w)?; self.call("Ty::buffer", &[w]) }
            Ty::Thing(k) => { let k = self.global(match k { Lent::Output => "Lent::output", Lent::Errors => "Lent::errors", Lent::Input => "Lent::input", Lent::Disk => "Lent::disk", Lent::Memory => "Lent::memory" })?; self.call("Ty::thing", &[k]) }
            Ty::Lanes(n, w) => {
                let (n, w) = (self.number(n as usize)?, self.width(w)?);
                let lane = self.call("LaneTy::word", &[w])?;
                self.call("Ty::lanes", &[n, lane])
            }
            Ty::Block(w) => { let w = self.width(w)?; self.call("Owning::block_ty", &[w]) }
            Ty::DiskPool => { let k = self.global("Owning::Kind::disk_pool")?; self.call("Ty::owning", &[k]) }
            Ty::Channel => { let k = self.global("Owning::Kind::channel")?; self.call("Ty::owning", &[k]) }
            Ty::ChBlock => {
                let w = self.number(64)?;
                let word = self.call("Owning::Item::word", &[w])?;
                let ch = self.global("Owning::Item::channel")?;
                let item = self.call("Owning::Item::beside", &[word, ch])?;
                let kind = self.call("Owning::Kind::block", &[item])?;
                self.call("Ty::owning", &[kind])
            }
            Ty::Answers(n) => { let (n, lane) = (self.number(n as usize)?, self.global("LaneTy::bit")?); self.call("Ty::lanes", &[n, lane]) }
        }
    }

    pub fn val(&mut self, t: Ty) -> Result<Local> {
        let t = self.ty(t)?;
        self.call("Val", &[t])
    }

    pub fn list_of(&mut self, elem: Local, xs: &[Local]) -> Result<Local> {
        let family = self.known("List")?;
        let family = &self.el.module.families[&family];
        let (nil, cons) = (family.named_constructor("Nil").unwrap(), family.named_constructor("Cons").unwrap());
        let (nil, cons) = (self.global_id(nil)?, self.global_id(cons)?);
        let mut out = self.apply(nil, &[elem])?;
        for &x in xs.iter().rev() { out = self.apply(cons, &[elem, x, out])?; }
        Ok(out)
    }

    pub fn tys(&mut self, us: &[Ty]) -> Result<Local> {
        let ty = self.global("Ty")?;
        let us = us.iter().map(|&u| self.ty(u)).collect::<Result<Vec<_>>>()?;
        self.list_of(ty, &us)
    }

    pub fn list_type(&mut self, elem: Local) -> Result<Local> {
        let list = self.known("List")?;
        let list = self.global_id(list)?;
        self.apply(list, &[elem])
    }

    /// Ways out, from the inside out.
    pub fn ways<'x>(&mut self, outs: impl Iterator<Item = &'x Vec<Ty>>) -> Result<Local> {
        let ty = self.global("Ty")?;
        let tys = self.list_type(ty)?;
        let outs = outs.map(|us| self.tys(us)).collect::<Result<Vec<_>>>()?;
        self.list_of(tys, &outs)
    }

    pub fn vals(&mut self, us: &[Ty]) -> Result<Local> {
        let us = self.tys(us)?;
        self.call("Vals", &[us])
    }

    pub fn push_all(&mut self, us: Local, ts: Local) -> Result<Local> {
        let ty = self.global("Ty")?;
        self.call("Table::push_all", &[ty, us, ts])
    }

    pub fn left(&mut self, outs: Local) -> Result<Local> { self.call("Left", &[outs]) }

    /// `(x, (y, …, ()))`, of the type `types(rest)` from each point on.
    fn row(&mut self, xs: &[(Local, Local)], tail: Vec<Local>) -> Result<Local> {
        let mut out = self.put(N::Triv(0))?;
        for (i, &(ty, x)) in xs.iter().enumerate().rev() { out = self.call("Pair::mk", &[ty, tail[i + 1], x, out])?; }
        Ok(out)
    }

    pub fn tuple(&mut self, us: &[Ty], xs: &[Local]) -> Result<Local> {
        let tail = (0..=us.len()).map(|i| self.vals(&us[i..])).collect::<Result<_>>()?;
        let xs = us.iter().zip(xs).map(|(&u, &x)| Ok((self.val(u)?, x))).collect::<Result<Vec<_>>>()?;
        self.row(&xs, tail)
    }

    pub fn place(&mut self, ts: Local, (n, t): (usize, Ty)) -> Result<Local> {
        let (ty, t, n) = (self.global("Ty")?, self.ty(t)?, self.number(n)?);
        let (option, some) = (self.known("Option")?, self.known("Some")?);
        let (option, some) = (self.global_id(option)?, self.global_id(some)?);
        let (option, some) = (self.apply(option, &[ty])?, self.apply(some, &[ty, t])?);
        let ok = self.plainly(option, some)?;
        self.call("Place::mk", &[ts, t, n, ok])
    }

    /// That the table has the value `v` at place `n`.
    pub fn holds_at(&mut self, t: Ty, v: Local) -> Result<Local> {
        let (value, t) = (self.global("Value")?, self.ty(t)?);
        let (option, some) = (self.known("Option")?, self.known("Some")?);
        let (option, some) = (self.global_id(option)?, self.global_id(some)?);
        let v = self.call("Value::mk", &[t, v])?;
        let (option, some) = (self.apply(option, &[value])?, self.apply(some, &[value, v])?);
        self.refl(option, some)
    }

    /// The same for several places, one after another.
    pub fn has_all(&mut self, ts: Local, env: Local, xs: &[(usize, Ty)], vs: &[Local]) -> Result<Local> {
        let us: Vec<_> = xs.iter().map(|x| x.1).collect();
        let mut out = self.put(N::Triv(0))?;
        for i in (0..xs.len()).rev() {
            let (u, rest) = (self.ty(us[i])?, self.tys(&us[i + 1..])?);
            let (x, more) = (self.place(ts, xs[i])?, self.places(ts, &xs[i + 1..])?);
            let (tail, p) = (self.tuple(&us[i + 1..], &vs[i + 1..])?, self.holds_at(us[i], vs[i])?);
            out = self.call("has_more", &[ts, env, u, rest, x, more, vs[i], tail, p, out])?;
        }
        Ok(out)
    }

    pub fn places(&mut self, ts: Local, xs: &[(usize, Ty)]) -> Result<Local> {
        let us: Vec<_> = xs.iter().map(|x| x.1).collect();
        let tail = (0..=us.len()).map(|i| {
            let us = self.tys(&us[i..])?;
            self.call("Places", &[ts, us])
        }).collect::<Result<_>>()?;
        let xs = xs.iter().map(|&x| {
            let t = self.ty(x.1)?;
            Ok((self.call("Place", &[ts, t])?, self.place(ts, x)?))
        }).collect::<Result<Vec<_>>>()?;
        self.row(&xs, tail)
    }

    /// Label `k`, counted from the inside.
    pub fn label(&mut self, outs: &[Vec<Ty>], k: usize) -> Result<Local> {
        let ty = self.global("Ty")?;
        let tys = self.list_type(ty)?;
        let (rest, us) = (self.ways(outs[k + 1..].iter())?, self.tys(&outs[k])?);
        let mut l = self.call("In::here", &[tys, rest, us])?;
        for i in (0..k).rev() {
            let (rest, u) = (self.ways(outs[i + 1..].iter())?, self.tys(&outs[i])?);
            l = self.call("In::there", &[tys, rest, us, u, l])?;
        }
        Ok(l)
    }

    /// A label for each way that a routine returns.
    pub fn routes(&mut self, outs: &[Vec<Ty>], labels: &[usize], os: &[Vec<Ty>]) -> Result<Local> {
        let (ways, ty) = (self.ways(outs.iter())?, self.global("Ty")?);
        let tys = self.list_type(ty)?;
        let label_in = self.el.module.built_by(self.id("In::here")).unwrap();
        let label_in = self.global_id(label_in)?;
        let mut types = vec![self.put(N::Unit(0))?];
        for o in os.iter().rev() {
            let o = self.tys(o)?;
            let one = self.apply(label_in, &[tys, ways, o])?;
            let rest = *types.last().unwrap();
            types.push(one);
            let both = self.call("Pair", &[one, rest])?;
            types.push(both);
        }
        let mut out = self.put(N::Triv(0))?;
        for (i, &k) in labels.iter().enumerate().rev() {
            let at = 2 * (os.len() - 1 - i);
            let l = self.label(outs, k)?;
            out = self.call("Pair::mk", &[types[at + 1], types[at], l, out])?;
        }
        Ok(out)
    }

    pub fn word_type(&mut self, w: Width) -> Result<Local> {
        let (word, n) = (self.known("BitVec")?, self.number(w.bits() as usize)?);
        let word = self.global_id(word)?;
        self.apply(word, &[n])
    }

    // Scopes.

    pub fn empty_scope(&mut self) -> Result<Scope> {
        let ty = self.global("Ty")?;
        let ts = self.call("Table::empty", &[ty])?;
        let env = self.global("no_values")?;
        Ok(Scope { size: 0, trees: vec![], ts, env: Fun { f: env, level: 0 }, facts: Facts::default() })
    }

    /// The scope with one more value.
    pub fn grow(&mut self, s: &Scope, t: Ty, v: Local) -> Result<Scope> {
        let (elem, value) = (self.global("Ty")?, self.global("Value")?);
        let ty = self.ty(t)?;
        let held = self.call("Value::mk", &[ty, v])?;
        let mut trees = s.trees.clone();
        let new = if let [.., far, near] = trees[..] && near.size == far.size {
            trees.truncate(trees.len() - 2);
            let size = 2 * near.size + 1;
            let half = self.number(near.size)?;
            let n = self.number(size)?;
            let is = self.refl(Local::NAT, n)?;
            let whole = self.call("whole_node", &[elem, ty, half, near.ty, far.ty, n, is, near.whole, far.whole])?;
            let (l, r, p, q) = (self.at(near.value)?, self.at(far.value)?, self.at(near.alike)?, self.at(far.alike)?);
            let tree = self.call("SkewTree::node", &[value, held, half, l, r])?;
            let alike = self.call("alike_node", &[ty, v, half, near.ty, far.ty, l, r, p, q])?;
            Tree { size, ty: self.call("SkewTree::node", &[elem, ty, half, near.ty, far.ty])?, whole, value: self.name(tree)?, alike: self.name(alike)? }
        } else {
            let tree = self.call("SkewTree::leaf", &[value, held])?;
            let alike = self.call("alike_one", &[ty, v])?;
            Tree { size: 1, ty: self.call("SkewTree::leaf", &[elem, ty])?, whole: self.call("whole_one", &[elem, ty])?, value: self.name(tree)?, alike: self.name(alike)? }
        };
        trees.push(new);
        // The oldest trees come last in the table.
        let mut types = self.call("SkewSpine::nil", &[elem])?;
        let mut values = self.call("SkewSpine::nil", &[value])?;
        let mut whole = self.call("whole_none", &[elem])?;
        let mut alike = self.global("alike_none")?;
        let mut count = 0;
        for t in &trees {
            let prev = self.number(count)?;
            count += t.size;
            let (size, n) = (self.number(t.size)?, self.number(count)?);
            let sum = self.refl(Local::NAT, n)?;
            let (tree, p) = (self.at(t.value)?, self.at(t.alike)?);
            whole = self.call("whole_more", &[elem, size, t.ty, prev, types, n, sum, t.whole, whole])?;
            alike = self.call("alike_more", &[size, t.ty, types, tree, values, p, alike])?;
            types = self.call("SkewSpine::cons", &[elem, size, t.ty, types])?;
            values = self.call("SkewSpine::cons", &[value, size, tree, values])?;
        }
        let size = self.number(count)?;
        let ts = self.call("filled", &[elem, size, types, whole])?;
        let env = self.call("valued", &[ts, values, alike])?;
        Ok(Scope { size: count, trees, ts, env: self.name(env)?, facts: s.facts.clone() })
    }
}
