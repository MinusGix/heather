//! `bv_decide` settles goals about fixed-width words.
//!
//! The goal and the hypotheses are read into a circuit, one line of gates for
//! each operation. An untrusted SAT solver looks for bits that make the goal
//! false. If there are none, its refutation becomes a closed term of
//! `lib/std/tactic/bv/clause.hthr`, which the kernel evaluates. If there are
//! some, they are reported as a counterexample.
//!
//! Everything here is untrusted. A theorem of `lib/std/tactic/bv` stands
//! behind each line, and the kernel checks the finished proof.
use super::*;
use crate::solve::Node as N;
use heather_k1::hash::HashMap;
use std::collections::BTreeMap;
use heather_sat::circuit::{Circuit, Decision, Gate, Line, Literal, Refutation, Rule, Wire, WireId};

/// Give up after this many conflicts. Proofs of that length are far longer
/// than the kernel accepts.
const CONFLICTS: u32 = 200_000;
const WIDEST: u32 = 1024;

mod certificate;
mod read;
mod sum;

/// The gates of `word.hthr`, with what they compute.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Kind { IsTrue, And, Or, Xor, Sums, Carries, Agrees, Picks }

impl Kind {
    fn truth(self) -> Gate {
        let same = |a: bool, b: bool| a == b;
        match self {
            Kind::IsTrue => Gate::new(|a, _, _, _| a),
            Kind::And => Gate::new(|a, b, z, _| same(z, a && b)),
            Kind::Or => Gate::new(|a, b, z, _| same(z, a || b)),
            Kind::Xor => Gate::new(|a, b, z, _| same(z, a != b)),
            Kind::Sums => Gate::new(|a, b, c, z| same(z, a ^ b ^ c)),
            Kind::Carries => Gate::new(|a, b, c, z| same(z, a && b || c && (a || b))),
            Kind::Agrees => Gate::new(|a, b, c, z| same(z, c && a == b)),
            Kind::Picks => Gate::new(|c, a, b, z| same(z, if c { a } else { b })),
        }
    }
}

/// A word or a bit, with the wire that carries it and the proof of that.
#[derive(Clone, Copy)]
struct Carried { wire: WireId, proof: Local }

/// Two inputs and what a gate makes of them, for the next use of the gate.
#[derive(Clone, Copy)]
struct Shared { inputs: [(Local, Carried); 2], output: Carried }

/// Something the circuit knows nothing about.
struct Atom { term: Local, wire: WireId, width: Option<u32> }

/// A line of the circuit, with its statement and the proof that it holds.
struct Stated { kind: Kind, line: Line, statement: Local, proof: Local }

/// A family of variables: what it stands for, how many of them there are, and
/// its number in the certificate, which is known once the solver is done.
struct Family { row: Local, width: u32, index: Local }

struct Front<'e, 'a, 'b> {
    el: &'e mut Elab<'a, 'b>,
    d: usize,
    circuit: Circuit,
    /// All families but the first.
    families: Vec<Family>,
    /// The bits that share the first family, with their final positions.
    pool: Vec<(Local, Local)>,
    lines: Vec<Stated>,
    /// The values of the variables, filled in once all are known.
    value: Local,
    words: HashMap<Local, Carried>,
    /// When reading x gave a simpler word y, keep y and the proof of x = y.
    rewrites: HashMap<Local, (Local, Local)>,
    /// Only try the coefficient rule for complements after reading one.
    saw_complement: bool,
    bits: HashMap<Local, Carried>,
    numbers: HashMap<Local, Option<read::Number>>,
    /// The order of the parts of a sum: that in which they were first seen.
    parts: HashMap<Local, (u32, Local)>,
    /// Where the sum being read mentions a part, to be numbered in the end.
    places: Vec<(u32, Local)>,
    /// Gates by operation, width and the wires they read.
    shared: HashMap<(Op, u32, WireId, WireId), Shared>,
    atoms: Vec<Atom>,
    /// The first part of a proposition that wasn't about words or bits.
    refused: Option<Local>,
    bool_type: Local,
    zero: Local,
    globals: HashMap<&'static str, u32>,
    ops: HashMap<u32, Op>,
    wire_terms: HashMap<WireId, Local>,
    /// One copy of every term that was read, so that equal terms have equal ids.
    nodes: HashMap<N, Local>,
    copies: HashMap<Local, Local>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Op {
    // Words.
    Add, Sub, Mul, Band, Bor, Bxor, Complement, Zero, AllOnes, OfNat, Resize, SignExtend,
    ShiftLeft, ShiftRight, SignedShift, Concat, TakeLow, DropLow, Repeat, Cons,
    // Bits.
    True, False, Not, And, Or, Xor, BitAt, EqBit, LessBit, AtMostBit, SignedLessBit, CarryOut, BorrowOut,
    NumberAtMost, NumberSame,
    // Numbers.
    ToNat, Plus, Minus, Times, Over, Rest,
    // Propositions.
    Both, Either, Agree, SignedLess, SignedAtMost, AtMost, Less,
    // A match on a bit.
    Cases,
}

const OPS: &[(&str, Op)] = &[
    ("BitVec::add", Op::Add), ("BitVec::sub", Op::Sub), ("BitVec::mul", Op::Mul), ("BitVec::band", Op::Band), ("BitVec::bor", Op::Bor),
    ("BitVec::bxor", Op::Bxor), ("BitVec::complement", Op::Complement), ("BitVec::zero", Op::Zero),
    ("BitVec::all_ones", Op::AllOnes), ("BitVec::of_nat", Op::OfNat), ("BitVec::resize", Op::Resize),
    ("BitVec::sresize", Op::SignExtend), ("BitVec::shift_left", Op::ShiftLeft), ("BitVec::shift_right", Op::ShiftRight),
    ("BitVec::arithmetic_shift_right", Op::SignedShift), ("BitVec::concat", Op::Concat), ("BitVec::take_low", Op::TakeLow),
    ("BitVec::drop_low", Op::DropLow), ("BitVec::repeat_bit", Op::Repeat), ("BCons", Op::Cons),
    ("Bool::not", Op::Not), ("Bool::and", Op::And), ("Bool::or", Op::Or), ("Bool::xor", Op::Xor),
    ("BitVec::bit_at", Op::BitAt), ("BitVec::eq_bit", Op::EqBit), ("BitVec::unsigned_lt_bit", Op::LessBit),
    ("BitVec::unsigned_le_bit", Op::AtMostBit), ("BitVec::signed_lt_bit", Op::SignedLessBit),
    ("BitVec::carry_out", Op::CarryOut), ("BitVec::borrow_out", Op::BorrowOut), ("BitVec::to_nat", Op::ToNat),
    ("And", Op::Both), ("Or", Op::Either), ("Iff", Op::Agree), ("BitVec::signed_lt", Op::SignedLess),
    ("BitVec::signed_le", Op::SignedAtMost),
];

/// Operations on numbers have common names, which other modules may use too.
/// So `number.hthr` has a definition for each, and its body names the operation.
const NAMED: &[(&str, Op)] = &[
    ("BvDecide::plus_of", Op::Plus), ("BvDecide::minus_of", Op::Minus), ("BvDecide::times_of", Op::Times),
    ("BvDecide::over_of", Op::Over), ("BvDecide::rest_of", Op::Rest), ("BvDecide::at_most_of", Op::AtMost),
    ("BvDecide::less_of", Op::Less), ("BvDecide::at_most_bit_of", Op::NumberAtMost), ("BvDecide::same_bit_of", Op::NumberSame),
];

/// What the proofs mention besides [OPS].
const LIBRARY: &[&str] = &[
    "BvDecide::Also", "BvDecide::AndBit", "BvDecide::AndFamily", "BvDecide::AndPart", "BvDecide::Both", "BvDecide::Complemented",
    "BvDecide::Done", "BvDecide::Earlier", "BvDecide::Family", "BvDecide::First", "BvDecide::Fixed",
    "BvDecide::Given", "BvDecide::Here", "BvDecide::Hint", "BvDecide::Inverted", "BvDecide::Join",
    "BvDecide::Minus", "BvDecide::Statement::mk", "BvDecide::NoBit", "BvDecide::NoFamily", "BvDecide::NoHint",
    "BvDecide::NoPart", "BvDecide::Num", "BvDecide::Part", "BvDecide::Plus", "BvDecide::Says", "BvDecide::Second",
    "BvDecide::Skip", "BvDecide::Spread", "BvDecide::Step", "BvDecide::Then", "BvDecide::Times",
    "BvDecide::TimesFixed", "BvDecide::Unused", "BvDecide::add_line", "BvDecide::again_bit", "BvDecide::again_row",
    "BvDecide::again_word", "BvDecide::agree_at", "BvDecide::agree_hold", "BvDecide::agree_line",
    "BvDecide::agree_row", "BvDecide::agree_start", "BvDecide::agreement_is", "BvDecide::agrees",
    "BvDecide::all_ones_is", "BvDecide::all_stages", "BvDecide::always", "BvDecide::assume", "BvDecide::at_most_is",
    "BvDecide::at_most_number", "BvDecide::at_most_number_bit", "BvDecide::bit", "BvDecide::bit_by_shift",
    "BvDecide::bit_choice_line", "BvDecide::bit_is", "BvDecide::bool_line", "BvDecide::borrow_out_is",
    "BvDecide::borrow_row", "BvDecide::both_hold", "BvDecide::carries", "BvDecide::carries_are",
    "BvDecide::carry_at", "BvDecide::carry_line", "BvDecide::carry_out_is", "BvDecide::carry_row",
    "BvDecide::carry_start", "BvDecide::choice_line", "BvDecide::choice_number", "BvDecide::choose",
    "BvDecide::combines", "BvDecide::common_result", "BvDecide::complement_add_one", "BvDecide::complement_is",
    "BvDecide::concat_is", "BvDecide::conclude_packed",
    "BvDecide::cons_is", "BvDecide::difference_number", "BvDecide::divide", "BvDecide::drop_low_is", "BvDecide::either",
    "BvDecide::equal_bits", "BvDecide::equal_bools", "BvDecide::equal_is", "BvDecide::equal_numbers",
    "BvDecide::equal_words", "BvDecide::fact_line", "BvDecide::false_bit",
    "BvDecide::false_is", "BvDecide::far_or_near", "BvDecide::first_line", "BvDecide::fixed_number",
    "BvDecide::follows", "BvDecide::instance", "BvDecide::inverted_is", "BvDecide::is_true",
    "BvDecide::later_lines", "BvDecide::learn", "BvDecide::left_far", "BvDecide::left_step", "BvDecide::less_is",
    "BvDecide::less_number", "BvDecide::limit", "BvDecide::multiplied", "BvDecide::never", "BvDecide::no",
    "BvDecide::no_lines", "BvDecide::no_stage", "BvDecide::no_width", "BvDecide::not_bit", "BvDecide::not_is",
    "BvDecide::nothing", "BvDecide::number_at_most", "BvDecide::number_is", "BvDecide::number_less",
    "BvDecide::offset", "BvDecide::one_add_complement", "BvDecide::one_holds", "BvDecide::one_more", "BvDecide::outcome", "BvDecide::outside_is",
    "BvDecide::packed_lines", "BvDecide::packed_problem", "BvDecide::picks",
    "BvDecide::pooled", "BvDecide::pooled_is", "BvDecide::product_number", "BvDecide::propagate",
    "BvDecide::quotient_number", "BvDecide::read", "BvDecide::remainder_number", "BvDecide::repeat_is",
    "BvDecide::resize_is", "BvDecide::right_far", "BvDecide::right_step", "BvDecide::rule", "BvDecide::same_bit",
    "BvDecide::same_number", "BvDecide::same_number_bit", "BvDecide::same_value", "BvDecide::same_word",
    "BvDecide::says_true", "BvDecide::shift_left_is", "BvDecide::shift_right_is", "BvDecide::sign_extend_is",
    "BvDecide::signed_at_most_words", "BvDecide::signed_far", "BvDecide::signed_less",
    "BvDecide::signed_less_words", "BvDecide::signed_shift_is", "BvDecide::signed_step", "BvDecide::stage",
    "BvDecide::sub_line", "BvDecide::sub_self", "BvDecide::sum_number", "BvDecide::sums", "BvDecide::sums_equal", "BvDecide::swapped_bit",
    "BvDecide::swapped_word", "BvDecide::take_low_is", "BvDecide::through", "BvDecide::times_flipped",
    "BvDecide::times_one", "BvDecide::times_power", "BvDecide::true_bit", "BvDecide::true_is", "BvDecide::turn_add",
    "BvDecide::turn_and", "BvDecide::turn_mul", "BvDecide::turn_or", "BvDecide::turn_xor", "BvDecide::turn_zip",
    "BvDecide::variable", "BvDecide::wide", "BvDecide::wide_number", "BvDecide::wide_same", "BvDecide::wires_agree",
    "BvDecide::word_is", "BvDecide::word_of_number", "BvDecide::word_of_product", "BvDecide::word_of_same",
    "BvDecide::word_of_sum", "BvDecide::word_value", "BvDecide::yes", "BvDecide::zero_is",
    "BvDecide::zip_left", "BvDecide::zip_line", "BvDecide::zip_right", "BvDecide::zip_signed",
    "Bool", "BitVec", "BitVec::neg",
];

impl crate::Module {
    /// What `bv_decide` takes from the library, for a driver that loads on demand.
    pub fn bv_names() -> impl Iterator<Item = &'static str> { LIBRARY.iter().chain(OPS.iter().chain(NAMED).map(|(name, _)| name)).copied() }
}

impl Elab<'_, '_> {
    pub(super) fn bv_decide(&mut self, args: &[Node<Arg>], goal: Local, d: usize) -> Result<Local> {
        let mut facts = vec![];
        for arg in args {
            if arg.kind.name.is_some() { return Err(err("bv_decide takes facts, which have no names").at(arg.span)) }
            facts.push((self.infer(arg.kind.value, d)?, arg.span));
        }
        self.resolve()?;
        self.a.fuel = crate::CERTIFICATE_GAS;
        let goal = self.a.zonk(goal)?;
        let mut front = Front::new(self, d)?;
        let Some(judged) = front.proposition(goal)? else { return Err(front.refusal(goal)) };
        for ((fact, ty), span) in facts {
            let ty = front.el.a.zonk(ty)?;
            if !front.fact(fact, ty)? { return Err(front.refusal(ty).at(span)) }
        }
        let skipped = front.hypotheses()?;
        front.finish(goal, judged, &skipped)
    }
}

impl<'e, 'a, 'b> Front<'e, 'a, 'b> {
    fn new(el: &'e mut Elab<'a, 'b>, d: usize) -> Result<Self> {
        let missing = "bv_decide needs `import std::tactic::bv_decide;`";
        // Look every name up first. A compact import loads what was missing and
        // tries again, so asking for one at a time would repeat all the work.
        if crate::Module::bv_names().filter(|name| el.module.known(name).is_none()).count() > 0 { return Err(err(missing)) }
        let boolean = el.module.known("Bool").ok_or_else(|| err(missing))?;
        let family = &el.module.families[&boolean];
        let mut ops: HashMap<u32, Op> = HashMap::default();
        for (name, op) in [("true", Op::True), ("false", Op::False)] {
            ops.insert(family.named_constructor(name).ok_or_else(|| err(missing))?, op);
        }
        ops.insert(family.rec, Op::Cases);
        for &(name, op) in OPS {
            if let Some(id) = el.module.known(name) { ops.insert(id, op); }
        }
        for &(name, op) in NAMED {
            let id = el.module.known(name).unwrap();
            let Some(&Some(body)) = el.module.definitions.get(id as usize) else { return Err(err(missing)) };
            let mut body = el.a.import(el.module, body, 0, 0)?;
            while let N::Lam(_, inner) = el.a.get(body) { body = inner }
            if let (N::Global(id, _), _) = el.a.head_args(body) { ops.insert(id, op); }
        }
        let bool_type = el.a.put(N::Global(boolean, 0))?;
        let row = el.a.put(N::Pi(Local::NAT, bool_type))?;
        let rows = el.a.put(N::Pi(Local::NAT, row))?;
        let value = el.a.fresh(el.ctx, rows)?;
        let zero = el.a.put(N::Lit(0))?;
        let mut circuit = Circuit::default();
        circuit.family();
        Ok(Self {
            el, d, circuit, families: vec![], pool: vec![], lines: vec![], value, words: HashMap::default(), rewrites: HashMap::default(),
            saw_complement: false, bits: HashMap::default(), numbers: HashMap::default(), parts: HashMap::default(), places: vec![], shared: HashMap::default(), atoms: vec![], refused: None, bool_type, zero,
            globals: HashMap::default(), ops, wire_terms: HashMap::default(), nodes: HashMap::default(),
            copies: HashMap::default(),
        })
    }

    fn refusal(&mut self, p: Local) -> Box<Error> {
        let part = self.refused.unwrap_or(p);
        let (part, depth) = (self.el.format_local(part, self.el.ctx.len()), self.el.ctx.len());
        let whole = self.el.format_local(p, depth);
        let quantified = self.el.a.whnf(self.el.module, p, self.d).is_ok_and(|p| matches!(self.el.a.get(p), N::Pi(..)));
        err(if quantified && self.refused.is_none() {
            format!("bv_decide: `{whole}` starts with a quantifier. Name the variable first, with `λ x =>` or as a parameter")
        } else {
            format!("bv_decide: can't read `{part}` as a claim about words and bits of known width")
        })
    }

    /// Use a proof as a line of the circuit, if its type can be read.
    fn fact(&mut self, proof: Local, ty: Local) -> Result<bool> {
        let Some(judged) = self.proposition(ty)? else { return Ok(false) };
        let w = self.bit(judged.bit)?;
        let args = [self.value, ty, judged.bit, judged.reflects, self.wire(w.wire)?, w.proof, proof];
        let proof = self.call("BvDecide::fact_line", &args)?;
        self.line(Kind::IsTrue, 1, &[w.wire], proof)?;
        Ok(true)
    }

    /// Use every hypothesis that can be read. Returns the names of the others,
    /// except those that aren't comparisons at all.
    fn hypotheses(&mut self) -> Result<Vec<String>> {
        let mut skipped = vec![];
        for i in 0..self.el.ctx.len() {
            let (name, ty) = self.el.ctx[i];
            let back = (self.el.ctx.len() - i) as u32;
            let ty = self.el.a.shift(ty, back)?;
            let ty = self.el.a.zonk(ty)?;
            let proof = self.el.a.put(N::Var(back - 1))?;
            self.refused = None;
            let read = match self.fact(proof, ty) {
                Err(e) if matches!(&*e.message, "fuel" | "depth") => return Err(e),
                Err(_) => { self.refused = Some(ty); false }
                Ok(read) => read,
            };
            if !read && self.refused.is_some() && let Some(name) = name { skipped.push(self.el.ast[name].to_string()) }
        }
        Ok(skipped)
    }

    // Terms.

    fn copy(&mut self, x: Local) -> Result<Local> {
        if let Some(&y) = self.copies.get(&x) { return Ok(y) }
        let x = self.el.a.zonk(x)?;
        self.copy_at(x, 0)
    }

    fn copy_at(&mut self, x: Local, d: usize) -> Result<Local> {
        if let Some(&y) = self.copies.get(&x) { return Ok(y) }
        self.el.a.tick(d)?;
        let node = self.el.a.get(x).map(|y, _| self.copy_at(y, d + 1))?;
        let y = match self.nodes.get(&node) {
            Some(&y) => y,
            None => {
                let y = self.el.a.put(node)?;
                self.nodes.insert(node, y);
                y
            }
        };
        self.copies.insert(x, y);
        self.copies.insert(y, y);
        Ok(y)
    }

    fn global(&mut self, name: &'static str) -> Result<Local> {
        let id = match self.globals.get(name) {
            Some(&id) => id,
            None => {
                debug_assert!(LIBRARY.contains(&name) || OPS.iter().any(|(op, _)| *op == name), "{name} isn't listed");
                let id = self.el.module.known(name).ok_or_else(|| err(format!("bv_decide: `{name}` is missing from the library")))?;
                self.globals.insert(name, id);
                id
            }
        };
        let zero = vec![0; self.el.module.arity(id).into()];
        let levels = self.el.a.levels.list(zero)?;
        self.el.a.put(N::Global(id, levels))
    }

    fn call(&mut self, name: &'static str, args: &[Local]) -> Result<Local> {
        let f = self.global(name)?;
        self.el.a.apply(f, args)
    }

    fn number(&mut self, n: Vec<u64>) -> Result<Local> {
        let n = self.el.a.number(n)?;
        self.el.a.put(n)
    }

    fn small(&mut self, n: u32) -> Result<Local> { self.el.a.put(N::Lit(n.into())) }

    fn bool(&mut self, b: bool) -> Result<Local> {
        let op = if b { Op::True } else { Op::False };
        let id = *self.ops.iter().find(|(_, o)| **o == op).unwrap().0;
        self.el.a.put(N::Global(id, 0))
    }

    /// `Refl()` where the kernel has to work out that a check gives `true`.
    fn checked(&mut self) -> Result<Local> {
        let yes = self.bool(true)?;
        self.el.a.put(N::Refl(self.bool_type, yes))
    }

    fn wire(&mut self, w: WireId) -> Result<Local> {
        if let Some(&t) = self.wire_terms.get(&w) { return Ok(t) }
        let t = match self.circuit.get(w).clone() {
            Wire::Num(0, _) => self.call("BvDecide::nothing", &[])?,
            Wire::Num(n, c) => {
                let args = [self.small(n)?, self.number(c)?];
                self.call("BvDecide::Num", &args)?
            }
            Wire::Family(j) => {
                let j = self.families[j as usize - 1].index;
                self.call("BvDecide::Family", &[j])?
            }
            Wire::Inverted(x) => {
                let x = self.wire(x)?;
                self.call("BvDecide::Inverted", &[x])?
            }
            Wire::Join(n, lo, hi) => {
                let args = [self.small(n)?, self.wire(lo)?, self.wire(hi)?];
                self.call("BvDecide::Join", &args)?
            }
            Wire::Skip(k, x) => {
                let args = [self.small(k)?, self.wire(x)?];
                self.call("BvDecide::Skip", &args)?
            }
            Wire::Spread(k, x) if *self.circuit.get(x) == Wire::Family(0) => {
                let args = [self.pool[k as usize].1, self.call("BvDecide::Family", &[self.zero])?];
                self.call("BvDecide::Spread", &args)?
            }
            Wire::Spread(k, x) => {
                let args = [self.small(k)?, self.wire(x)?];
                self.call("BvDecide::Spread", &args)?
            }
        };
        self.wire_terms.insert(w, t);
        Ok(t)
    }

    fn gate(&mut self, kind: Kind) -> Result<Local> {
        let f = match kind {
            Kind::IsTrue => return self.global("BvDecide::is_true"),
            Kind::Sums => return self.global("BvDecide::sums"),
            Kind::Carries => return self.global("BvDecide::carries"),
            Kind::Agrees => return self.global("BvDecide::agrees"),
            Kind::Picks => return self.global("BvDecide::picks"),
            Kind::And => self.global("Bool::and")?,
            Kind::Or => self.global("Bool::or")?,
            Kind::Xor => self.global("Bool::xor")?,
        };
        self.call("BvDecide::combines", &[f])
    }

    // The circuit.

    fn nothing(&mut self) -> WireId { self.circuit.number(0, 0) }

    fn line(&mut self, kind: Kind, count: u32, inputs: &[WireId], proof: Local) -> Result<()> {
        let mut all = [self.nothing(); 4];
        all[..inputs.len()].copy_from_slice(inputs);
        let mut args = vec![self.gate(kind)?, self.small(count)?];
        for w in all { args.push(self.wire(w)?); }
        let statement = self.call("BvDecide::Statement::mk", &args)?;
        self.lines.push(Stated { kind, line: Line { gate: kind.truth(), count, inputs: all }, statement, proof });
        Ok(())
    }

    /// A new family of variables standing for `row`, a function from positions.
    /// `lemma` turns that into a statement about its wire.
    fn family(&mut self, width: u32, row: Local, lemma: &'static str, args: &[Local]) -> Result<Carried> {
        let wire = self.circuit.family();
        let index = self.el.a.fresh(&[], Local::NAT)?;
        self.families.push(Family { row, width, index });
        let ty = self.el.a.put(N::Pi(Local::NAT, self.bool_type))?;
        let same = self.el.a.put(N::Refl(ty, row))?;
        let mut all = vec![self.value];
        all.extend_from_slice(args);
        all.extend([index, same]);
        Ok(Carried { wire, proof: self.call(lemma, &all)? })
    }

    fn new_word(&mut self, n: u32, x: Local) -> Result<Carried> {
        let width = self.small(n)?;
        let row = self.call("BvDecide::bit", &[width, x])?;
        self.family(n, row, "BvDecide::word_is", &[width, x])
    }

    fn new_bit(&mut self, b: Local) -> Result<Carried> {
        let k = self.pool.len() as u32;
        let index = self.el.a.fresh(&[], Local::NAT)?;
        self.pool.push((b, index));
        let pool = self.circuit.wire(Wire::Family(0));
        let wire = self.circuit.wire(Wire::Spread(k, pool));
        let args = [self.value, b, self.zero, index, self.el.a.put(N::Refl(self.bool_type, b))?];
        Ok(Carried { wire, proof: self.call("BvDecide::pooled_is", &args)? })
    }

    fn counterexample(&mut self, values: &[bool], skipped: &[String]) -> Box<Error> {
        let stride = self.circuit.stride as usize;
        let (mut variables, mut others) = (vec![], vec![]);
        for i in 0..self.atoms.len() {
            let Atom { term, wire, width } = self.atoms[i];
            let name = self.el.format_local(term, self.el.ctx.len());
            let value = match (self.circuit.get(wire).clone(), width) {
                (Wire::Family(j), Some(n)) => {
                    let bits = &values[j as usize * stride..][..n as usize];
                    let mut words = vec![0u64; bits.len().div_ceil(64)];
                    for (i, _) in bits.iter().enumerate().filter(|(_, b)| **b) { words[i / 64] |= 1 << (i % 64) }
                    while words.last() == Some(&0) { words.pop(); }
                    k1_arena::nat::decimal(&words)
                }
                (Wire::Spread(k, _), _) => values[k as usize].to_string(),
                _ => continue,
            };
            let is_variable = matches!(self.el.a.get(term), N::Var(_));
            if is_variable { &mut variables } else { &mut others }.push(format!("  {name} = {value}"));
        }
        let mut message = String::from("bv_decide: the goal can be false");
        if !variables.is_empty() { message += &format!(", for example with\n{}", variables.join("\n")) }
        if !others.is_empty() {
            message += &format!("\nThese parts could have any value as far as bv_decide knows. Here they are\n{}", others.join("\n"));
        }
        if !skipped.is_empty() { message += &format!("\nIt didn't use {}, which it can't read", skipped.join(", ")) }
        err(message)
    }
}
