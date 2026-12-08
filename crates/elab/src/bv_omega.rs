//! `bv_omega`: word arithmetic lifted to Nat (docs/tactics/bv-omega-design.md).
//!
//! A generator, not a solver. It finds every `toNat` of a word in the goal
//! and in the facts in scope, takes each word apart through `add`, `sub`,
//! `ofNat`, `word_of_nat`, byte extraction and definitions that step to them,
//! and writes a proof as source. Each word's value is stated as `w.toNat() + Q = P` over
//! *forms*, `c₁ * a₁ + (… + k)` in a fixed atom order: forms add one lemma
//! step per atom, with literal coefficients the checker adds, so no fact
//! needs `omega`. Only the outermost words' bounds and each subtraction's
//! borrow go to `omega`; every other bound is passed down by lemma. The caller elaborates the source at the goal, so a wrong
//! fact is refused by the checker, never trusted.

use std::collections::{HashMap, HashSet};
use heather_kernel::rc::Rc;

use heather_kernel::term::{Term, Type};

use crate::omega_cert::{free_vars_of_type, integer_source, local_facts, named_args, nat_term_source, parse_generated_expr};
use crate::oracle::Unfold;
use crate::{Cx, Elaborator};


/// How many times a refused proof is written again with more words kept
/// as atoms (§5.1). Each round keeps the words every failing side
/// condition names; a second round is for a word whose side conditions
/// fail only once the first round's words are atoms.
pub(crate) const ATOM_ROUNDS: usize = 2;

#[derive(Clone)]
pub(crate) struct Generated {
    /// The proof, as source.
    pub source: String,
    /// The bindings every side condition is proved after (the atoms and each
    /// leaf's range), which a failure re-check needs in scope.
    pub prelude: String,
    /// Each side condition and the word it came from, in bundle order.
    pub obligations: Vec<Obligation>,
    /// Whether a careful attempt differs from this one: the goal was read
    /// off a word's fact, or a fact was restated untried.
    pub retry: bool,
    /// Sums and differences of words at a literal width whose side condition
    /// failed where a fact in scope mentions them, so the careful attempt
    /// left that fact out (§5.2): kept whole, a later round reads them
    /// through their wrap. Each with its width where it is a sum.
    pub wrapping: Vec<(String, Option<String>)>,
}

#[derive(Clone)]
pub(crate) struct Obligation {
    /// As generated source: qualified calls, like the rest of the proof.
    pub statement: String,
    /// As the refusal quotes it, with operators.
    pub shown: String,
    pub why: String,
    /// Over no atoms: a comparison of literals, which `trivial` decides.
    pub closed: bool,
    /// For a side condition proved given hypothesis words' facts (§2): its
    /// statement under the binders that take them, and the `λ` that does.
    pub probe: Option<(String, String)>,
    /// The words to keep as atoms when this side condition fails (§5.1):
    /// the innermost words under its own that a fact in scope mentions.
    pub atoms: Vec<String>,
    /// The word it came from, as the walk spelled it.
    pub word: String,
}

impl Obligation {
    /// The side condition as its stage proves it, type and proof, for a
    /// re-check of it alone.
    pub fn alone(&self) -> (String, String) {
        match &self.probe {
            Some((statement, lambda)) => (statement.clone(), format!("{lambda}omega")),
            None => (self.statement.clone(), "omega".into()),
        }
    }
}

// Generated arithmetic is spelled as qualified calls, never operators: an
// operator's dispatch infers its left operand in a probe session to find its
// carrier, and a fact's left operand is a whole word.
fn add(a: &str, b: &str) -> String {
    format!("nat::Nat::add({a}, {b})")
}

fn mul(a: &str, b: &str) -> String {
    format!("nat::Nat::mul({a}, {b})")
}

fn lt(a: &str, b: &str) -> String {
    format!("nat::Nat::Lt({a}, {b})")
}

fn le(a: &str, b: &str) -> String {
    format!("nat::Nat::Le({a}, {b})")
}

/// A Nat inside `ofNat(…)`, as the reifier read it (§3).
#[derive(Clone)]
enum NatSyn {
    Lit(i128),
    /// Nat atom `index`.
    Atom(usize),
    /// `x + y`, with both spelled.
    Add(Box<NatSyn>, Box<NatSyn>, String, String),
    /// `k * x` (`true`) or `x * k`, with `x` spelled.
    Scale(i128, bool, Box<NatSyn>, String),
    /// The `toNat` of a word the walk took apart: its fact is the proof.
    Word(usize),
}

#[derive(Clone)]
enum Kind {
    Leaf,
    /// `ofNat(c)` or `word_of_nat(n, c)`: its row lemma, `c` spelled, and `c` read.
    Value(&'static str, String, NatSyn),
    Add(usize, usize),
    Sub(usize, usize),
    /// A leaf whose value a fact in scope states (`toNat(w) = v`): the
    /// fact's proof (as `toNat(w) = v`), `v` spelled, and `v` read. Its bound
    /// is still its range.
    Defined(String, String, NatSyn),
}

#[derive(Clone)]
struct Node {
    /// The word as the walk met it, spelled for re-parsing.
    word: String,
    width: String,
    kind: Kind,
}

impl Node {
    /// Not taken apart: a leaf, or one whose value a fact states.
    fn is_leaf(&self) -> bool {
        matches!(self.kind, Kind::Leaf | Kind::Defined(..))
    }
}

#[derive(Clone)]
struct Walk<'a> {
    elab: &'a Elaborator,
    cx: &'a Cx,
    /// Nat atoms, spelled; every row is over `int::OfNat` of each.
    atoms: Vec<String>,
    atom_index: HashMap<String, usize>,
    nodes: Vec<Node>,
    node_index: HashMap<String, usize>,
    /// The nodes the last [`Walk::scan_type`] found at a `toNat`.
    found: Vec<usize>,
    /// Words whose `toNat` a fact in scope mentions. They are not unfolded:
    /// the writer stated what they know at that level (§3).
    stated: HashSet<String>,
    /// Words a fact in scope gives a value, `toNat(w) = v` either way round:
    /// the fact's proof as `toNat(w) = v`, and `v`.
    defined: HashMap<String, (String, Rc<Term>)>,
    /// The defined words being read, so a cycle of definitions ends in a leaf.
    defining: HashSet<String>,
    /// Decompositions and reflected comparisons, stated before arithmetic.
    bridges: Vec<(String, String, String)>,
    splits: HashMap<String, (String, String)>,
    /// Words kept as atoms because taking them apart left a side condition
    /// `omega` could not prove (§5.1): leaves, whatever their head.
    opaque: HashSet<String>,
    /// Sums and differences kept whole and read through their wrap (§5.2):
    /// a fact in scope about one was left out where it may wrap.
    wrapped: HashSet<String>,
}

impl<'a> Walk<'a> {
    fn atom(&mut self, source: String) -> usize {
        if let Some(&i) = self.atom_index.get(&source) {
            return i;
        }
        self.atoms.push(source.clone());
        self.atom_index.insert(source, self.atoms.len() - 1);
        self.atoms.len() - 1
    }

    fn literal(&self, t: &Rc<Term>) -> Option<i128> {
        nat_term_source(self.elab, self.cx, t).ok().as_deref().and_then(integer_source).filter(|v| *v >= 0)
    }

    /// A Nat term as the reifier reads it: literals, `+`, `Succ`, a literal
    /// factor, the `toNat` of a word; everything else is an atom.
    fn nat(&mut self, tm: &Rc<Term>) -> Result<NatSyn, String> {
        let source = nat_term_source(self.elab, self.cx, tm)?;
        if let Some(value) = integer_source(&source).filter(|v| *v >= 0) {
            return Ok(NatSyn::Lit(value));
        }
        if let Term::Succ(inner) = &**tm {
            let inner_source = nat_term_source(self.elab, self.cx, inner)?;
            return Ok(NatSyn::Add(Box::new(self.nat(inner)?), Box::new(NatSyn::Lit(1)), inner_source, "1".into()));
        }
        if let Some(args) = named_args(self.elab, tm, "nat::Nat::add")
            && let [left, right] = args.as_slice()
        {
            let (ls, rs) = (nat_term_source(self.elab, self.cx, left)?, nat_term_source(self.elab, self.cx, right)?);
            return Ok(NatSyn::Add(Box::new(self.nat(left)?), Box::new(self.nat(right)?), ls, rs));
        }
        if let Some(args) = named_args(self.elab, tm, "nat::Nat::mul")
            && let [left, right] = args.as_slice()
        {
            if let Some(k) = self.literal(left) {
                let inner = nat_term_source(self.elab, self.cx, right)?;
                return Ok(NatSyn::Scale(k, true, Box::new(self.nat(right)?), inner));
            }
            if let Some(k) = self.literal(right) {
                let inner = nat_term_source(self.elab, self.cx, left)?;
                return Ok(NatSyn::Scale(k, false, Box::new(self.nat(left)?), inner));
            }
        }
        // A word's fact states its value only when nothing below it
        // subtracts (its `Q` is zero); otherwise its `toNat` is an atom here.
        if let Some(args) = named_args(self.elab, tm, "bitvec::BitVec::toNat")
            && let [width, word] = args.as_slice()
            && let Some(node) = self.word(width, word)?
            && !self.subtracts(node)
        {
            return Ok(NatSyn::Word(node));
        }
        Ok(NatSyn::Atom(self.atom(source)))
    }

    fn subtracts(&self, n: usize) -> bool {
        match &self.nodes[n].kind {
            Kind::Sub(..) => true,
            Kind::Add(a, b) => self.subtracts(*a) || self.subtracts(*b),
            Kind::Value(_, _, syn) | Kind::Defined(_, _, syn) => self.syn_subtracts(syn),
            Kind::Leaf => false,
        }
    }

    fn syn_subtracts(&self, syn: &NatSyn) -> bool {
        match syn {
            NatSyn::Add(x, y, _, _) => self.syn_subtracts(x) || self.syn_subtracts(y),
            NatSyn::Scale(_, _, x, _) => self.syn_subtracts(x),
            NatSyn::Word(n) => self.subtracts(*n),
            _ => false,
        }
    }

    /// Find every `toNat` of a word in `tm`, through application spines.
    fn scan(&mut self, tm: &Rc<Term>) -> Result<(), String> {
        if let Some(args) = named_args(self.elab, tm, "bitvec::BitVec::toNat")
            && let [width, word] = args.as_slice()
        {
            if let Some(node) = self.word(width, word)? {
                self.found.push(node);
            }
            return Ok(());
        }
        if let Term::Succ(inner) = &**tm {
            return self.scan(inner);
        }
        for arg in crate::spelling::app_spine(tm).1 {
            self.scan(arg)?;
        }
        Ok(())
    }

    fn scan_type(&mut self, ty: &Type) -> Result<(), String> {
        match ty {
            Type::El { tm, .. } => self.scan(tm),
            Type::Id { lhs, rhs, .. } => {
                self.scan(lhs)?;
                self.scan(rhs)
            }
            _ => Ok(()),
        }
    }

    /// The word's node, built on first sight. `None` when the word does not
    /// spell, which leaves its `toNat` to `omega` as an opaque atom.
    fn word(&mut self, width: &Rc<Term>, word: &Rc<Term>) -> Result<Option<usize>, String> {
        let Some(w) = self.elab.spell_term_source(self.cx, width) else { return Ok(None) };
        self.word_at(w, word)
    }

    fn word_at(&mut self, w: String, word: &Rc<Term>) -> Result<Option<usize>, String> {
        let Some(spelled) = self.elab.spell_term_source(self.cx, word) else {
            return Ok(None);
        };
        if let Some(&node) = self.node_index.get(&spelled) {
            return Ok(Some(node));
        }

        let shape = if self.opaque.contains(&spelled) || self.wrapped.contains(&spelled) {
            Shape::Leaf
        } else if self.stated.contains(&spelled) {
            self.known(word).or_else(|| self.alias(word)).unwrap_or(Shape::Leaf)
        } else {
            self.shape(word)
        };
        let split = match &shape { Shape::Split(n, m, x, low) => Some((n.clone(), m.clone(), x.clone(), *low)), _ => None };
        let kind = match shape {
            Shape::Add(a, b) => match (self.word_at(w.clone(), &a)?, self.word_at(w.clone(), &b)?) {
                (Some(na), Some(nb)) => Kind::Add(na, nb),
                _ => Kind::Leaf,
            },
            Shape::Sub(a, b) => match (self.word_at(w.clone(), &a)?, self.word_at(w.clone(), &b)?) {
                (Some(na), Some(nb)) => Kind::Sub(na, nb),
                _ => Kind::Leaf,
            },
            Shape::Value(lemma, c) => {
                let c_source = nat_term_source(self.elab, self.cx, &c)?;
                Kind::Value(lemma, c_source, self.nat(&c)?)
            }
            Shape::Alias(local) => {
                if let Some(target) = self.word_at(w.clone(), &local)? {
                    let to = self.nodes[target].word.clone();
                    self.bridges.push((format!("__bv_alias{}", self.bridges.len()),
                        format!("bitvec::BitVec::toNat({spelled}) = bitvec::BitVec::toNat({to})"), "refl".into()));
                }
                Kind::Leaf
            }
            Shape::Leaf | Shape::Split(..) => self.defined_kind(&spelled)?,
        };
        if let Kind::Leaf = kind {
            self.atom(format!("bitvec::BitVec::toNat({spelled})"));
        }
        let index = self.nodes.len();
        self.node_index.insert(spelled.clone(), index);
        self.nodes.push(Node { word: spelled.clone(), width: w.clone(), kind });
        if let Some((n, m, x, is_low)) = split {
            let x_source = self.elab.spell_term_source(self.cx, &x).ok_or("could not spell split word")?;
            let ns = nat_term_source(self.elab, self.cx, &n)?;
            let ms = nat_term_source(self.elab, self.cx, &m)?;
            let key = format!("{ns}, {ms}, {x_source}");
            if let Some((low, high)) = self.splits.get(&key) {
                let half = if is_low { low } else { high };
                if half != &spelled {
                    self.bridges.push((format!("__bv_alias{}", self.bridges.len()),
                        format!("bitvec::BitVec::toNat({spelled}) = bitvec::BitVec::toNat({half})"), "refl".into()));
                }
            } else {
                // Register both halves as leaves before walking the input,
                // so the companion extraction cannot reopen this split.
                let low = if is_low { spelled.clone() } else { format!("bitvec::BitVec::take_low({key})") };
                let high = if is_low { format!("bitvec::BitVec::drop_low({key})") } else { spelled.clone() };
                self.splits.insert(key.clone(), (low.clone(), high.clone()));
                for (word, width) in [(&low, &ns), (&high, &ms)] {
                    if !self.node_index.contains_key(word) {
                        let i = self.nodes.len();
                        self.node_index.insert(word.clone(), i);
                        self.atom(format!("bitvec::BitVec::toNat({word})"));
                        self.nodes.push(Node { word: word.clone(), width: width.clone(), kind: Kind::Leaf });
                    }
                }
                let width = self.literal(&n).zip(self.literal(&m))
                    .and_then(|(n, m)| n.checked_add(m))
                    .map(|width| width.to_string()).unwrap_or_else(|| add(&ms, &ns));
                self.word_at(width, &x)?;
                let power = match self.literal(&n).and_then(|n| u32::try_from(n).ok()).filter(|n| *n < 127) {
                    Some(n) => (1i128 << n).to_string(),
                    None => format!("nat::Nat::pow(2, {ns})"),
                };
                let name = format!("__bv_split{}", self.bridges.len());
                let statement = format!("bitvec::BitVec::toNat({x_source}) = {}", add(&format!("bitvec::BitVec::toNat({low})"), &mul(&power, &format!("bitvec::BitVec::toNat({high})"))));
                self.bridges.push((name, statement, format!("bitvec_nat::toNat_take_drop({key})")));
            }
        }
        if let Kind::Leaf = self.nodes[index].kind {
            if self.wrapped.contains(&spelled) {
                self.wrap_value(&w, word, &spelled)?;
            }
            if self.opaque.contains(&spelled) {
                self.value_wrap(&w, word, &spelled)?;
            }
            self.mask_bound(&w, word, &spelled)?;
            self.zero_extend_value(word, &spelled)?;
            self.shift_right_value(&w, word, &spelled)?;
            self.shift_left_value(&w, word, &spelled)?;
            self.packed_value(&w, word, &spelled)?;
            self.division_value(&w, word, &spelled)?;
        }
        Ok(Some(index))
    }

    /// A quotient or remainder of words, `x / d` or `x % d`, is a leaf: its
    /// long division has no form. Beside its range it gets the laws over
    /// its value (`bitvec_div`): `x % d <= x`, and `x % d < d` and
    /// `x / d <= x` unless `d` is zero, each a disjunction `omega` splits
    /// only when it needs to, so a test `0 < d` or `d ≠ 0` on the path
    /// supplies the divisor. A divisor `ofNat(c)` of a positive literal
    /// within a literal width has the value `c` and states them plainly:
    /// `x % c < c`, and `x / c` as the two bounds `q * c <= x < q * c + c`,
    /// as `x >> k` is read. Where both halves of one such division are
    /// words here, the link `x = q * c + r` too. `x` and a divisor that may
    /// be zero are words of their own.
    fn division_value(&mut self, w: &str, word: &Rc<Term>, spelled: &str) -> Result<(), String> {
        const DIV: &str = "bitvec_div::BitVec::udiv";
        const REM: &str = "bitvec_div::BitVec::urem";
        let (args, remainder) = match named_args(self.elab, word, REM) {
            Some(args) => (args, true),
            None => match named_args(self.elab, word, DIV) {
                Some(args) => (args, false),
                None => return Ok(()),
            },
        };
        let [_, x, d] = args.as_slice() else { return Ok(()) };
        let (Some(xs), Some(ds)) = (self.elab.spell_term_source(self.cx, x), self.elab.spell_term_source(self.cx, d)) else {
            return Ok(());
        };
        if self.word_at(w.to_string(), x)?.is_none() {
            return Ok(());
        }
        let value = format!("bitvec::BitVec::toNat({spelled})");
        let dividend = format!("bitvec::BitVec::toNat({xs})");
        // `ofNat(c)` reads as `c` when `c < 2^w`, which the checker decides.
        let known = named_args(self.elab, d, "bitvec::BitVec::ofNat")
            .and_then(|args| args.get(1).and_then(|c| self.literal(c)))
            .filter(|c| *c > 0 && w.parse::<u32>().is_ok_and(|width| width >= 127 || *c < 1i128 << width));
        let lemma = |name: &str| format!("bitvec_div::BitVec::{name}");
        let mut facts = Vec::new();
        if remainder {
            facts.push((le(&value, &dividend), format!("{}({w}, {xs}, {ds})", lemma("toNat_urem_le"))));
        }
        match known {
            Some(c) => {
                let fit = format!("bitvec::BitVec::toNat_ofNat({w}, {c}, trivial)");
                if remainder {
                    facts.push((lt(&value, &c.to_string()), format!("{}({w}, {xs}, {ds}, {c}, {fit}, trivial)", lemma("toNat_urem_lt_value"))));
                } else {
                    let scaled = mul(&value, &c.to_string());
                    facts.push((le(&scaled, &dividend), format!("{}({w}, {xs}, {ds}, {c}, {fit})", lemma("toNat_udiv_mul_le_value"))));
                    facts.push((lt(&dividend, &add(&scaled, &c.to_string())),
                        format!("{}({w}, {xs}, {ds}, {c}, {fit}, trivial)", lemma("toNat_udiv_lt_value"))));
                }
                let other = if remainder { DIV } else { REM };
                let companion = format!("{other}({xs}, {ds})");
                if self.node_index.contains_key(&companion) {
                    let (q, r) = if remainder { (companion.as_str(), spelled) } else { (spelled, companion.as_str()) };
                    let link = format!("{dividend} = {}",
                        add(&mul(&format!("bitvec::BitVec::toNat({q})"), &c.to_string()), &format!("bitvec::BitVec::toNat({r})")));
                    facts.push((link, format!("{}({w}, {xs}, {ds}, {c}, {fit})", lemma("udiv_urem_value"))));
                }
            }
            None => {
                if self.word_at(w.to_string(), d)?.is_none() {
                    return Ok(());
                }
                let zero = le(&format!("bitvec::BitVec::toNat({ds})"), "0");
                let (bound, name) = if remainder {
                    (lt(&value, &format!("bitvec::BitVec::toNat({ds})")), "toNat_urem_lt_or")
                } else {
                    (le(&value, &dividend), "toNat_udiv_le_or")
                };
                facts.push((format!("logic::Or<{zero}, {bound}>"), format!("{}({w}, {xs}, {ds})", lemma(name))));
            }
        }
        for (statement, proof) in facts {
            if !self.bridges.iter().any(|(_, other, _)| other == &statement) {
                self.bridges.push((format!("__bv_divided{}", self.bridges.len()), statement, proof));
            }
        }
        Ok(())
    }

    /// A sum or a difference kept whole (§5.2), at a literal width, is read
    /// through its wrap: `toNat(a + b) = (toNat(a) + toNat(b)) % 2^w`
    /// (`toNat_add_mod`) and `toNat(a - b) = (toNat(a) + 2^w - toNat(b)) %
    /// 2^w` (`toNat_sub_mod`), its operands words of their own. The carry
    /// or the borrow is then a case of the remainder's quotient, so a test
    /// that rules it out (`base <= base + len`) is read, and a fact about
    /// the word is taken with no side condition. Only for words a failed
    /// attempt kept, so a proof that needed none is written as before.
    fn wrap_value(&mut self, w: &str, word: &Rc<Term>, spelled: &str) -> Result<(), String> {
        const ADD: &str = "bitvec_nat::BitVec::toNat_add_mod";
        const SUB: &str = "bitvec_nat::BitVec::toNat_sub_mod";
        let Some(width) = w.parse::<u32>().ok().filter(|width| *width < 127) else { return Ok(()) };
        let (a, b, sum) = match self.shape(word) {
            Shape::Add(a, b) => (a, b, true),
            Shape::Sub(a, b) => (a, b, false),
            _ => return Ok(()),
        };
        let lemma = if sum { ADD } else { SUB };
        if self.elab.key_of(lemma).is_none() {
            return Ok(());
        }
        let (Some(a_s), Some(b_s)) = (self.elab.spell_term_source(self.cx, &a), self.elab.spell_term_source(self.cx, &b)) else {
            return Ok(());
        };
        if self.word_at(w.to_string(), &a)?.is_none() || self.word_at(w.to_string(), &b)?.is_none() {
            return Ok(());
        }
        let power = (1i128 << width).to_string();
        let (a_value, b_value) = (format!("bitvec::BitVec::toNat({a_s})"), format!("bitvec::BitVec::toNat({b_s})"));
        let wrapped = if sum { add(&a_value, &b_value) } else { format!("nat::Nat::sub({}, {b_value})", add(&a_value, &power)) };
        let statement = format!("bitvec::BitVec::toNat({spelled}) = nat::Nat::mod({wrapped}, {power})");
        if !self.bridges.iter().any(|(_, other, _)| other == &statement) {
            self.bridges.push((format!("__bv_wrap{}", self.bridges.len()), statement, format!("{lemma}({w}, {a_s}, {b_s})")));
        }
        Ok(())
    }

    /// A word masked by another, `x & y`, is at most the mask
    /// (issues/bv-omega-masked-word-bound.md). Its leaf gets that fact beside
    /// its range: `<= m` when the mask is the numeral `m`, else `<= toNat(y)`,
    /// the mask read as a word of its own.
    fn mask_bound(&mut self, w: &str, word: &Rc<Term>, spelled: &str) -> Result<(), String> {
        let Some(args) = named_args(self.elab, word, "bitvec::BitVec::band") else { return Ok(()) };
        let [_, x, y] = args.as_slice() else { return Ok(()) };
        let (Some(xs), Some(ys)) = (self.elab.spell_term_source(self.cx, x), self.elab.spell_term_source(self.cx, y)) else {
            return Ok(());
        };
        let value = format!("bitvec::BitVec::toNat({spelled})");
        let numeral = named_args(self.elab, y, "bitvec::BitVec::ofNat")
            .and_then(|args| args.get(1).and_then(|c| self.literal(c)));
        if let Some(m) = numeral
            && self.low_mask_value(w, x, &xs, &value, m)?
        {
            return Ok(());
        }
        let (statement, proof) = match numeral {
            Some(m) => (le(&value, &m.to_string()), format!("bitvec_nat::BitVec::toNat_band_ofNat_le({w}, {xs}, {m})")),
            None => {
                self.word_at(w.to_string(), y)?;
                (le(&value, &format!("bitvec::BitVec::toNat({ys})")), format!("bitvec_nat::BitVec::toNat_band_le_right({w}, {xs}, {ys})"))
            }
        };
        if !self.bridges.iter().any(|(_, other, _)| other == &statement) {
            self.bridges.push((format!("__bv_mask{}", self.bridges.len()), statement, proof));
        }
        Ok(())
    }

    /// A mask of the low `k` bits, the numeral `2^k - 1` at a literal width
    /// of at least `k`, keeps the value modulo `2^k`
    /// (`toNat_band_low_mask`; issues/bv-omega-word-arithmetic-modulo.md):
    /// `(j + 1) & 3` is `(toNat(j) + 1) % 4`, with `x` a word of its own.
    /// A masked difference `(a - b) & m` is read through its wrap instead,
    /// `(toNat(a) + 2^w - toNat(b)) % 2^k` (`toNat_band_low_mask_sub`), and
    /// a masked sum as `(toNat(a) + toNat(b)) % 2^k`
    /// (`toNat_band_low_mask_add`): the borrow or carry is a case of the
    /// remainder's quotient, not a side condition, and the operation is
    /// never taken apart, so it owes no no-borrow or no-overflow. Only
    /// where `bitvec_shift_nat` is loaded; otherwise the mask is a bound.
    fn low_mask_value(&mut self, w: &str, x: &Rc<Term>, xs: &str, value: &str, m: i128) -> Result<bool, String> {
        const MASK: &str = "bitvec_shift_nat::BitVec::toNat_band_low_mask";
        const MASK_SUB: &str = "bitvec_shift_nat::BitVec::toNat_band_low_mask_sub";
        const MASK_ADD: &str = "bitvec_shift_nat::BitVec::toNat_band_low_mask_add";
        let Some(width) = w.parse::<u32>().ok().filter(|width| *width < 127) else { return Ok(false) };
        let Some(k) = (m + 1).checked_ilog2().filter(|k| 1i128 << k == m + 1 && *k <= width) else { return Ok(false) };
        if self.elab.key_of(MASK).is_none() {
            return Ok(false);
        }
        let power = (1i128 << k).to_string();
        let operation = |name: &str, lemma: &str| {
            named_args(self.elab, x, name)
                .filter(|_| self.elab.key_of(lemma).is_some() && !self.node_index.contains_key(xs))
                .map(|args| (args, name == "bitvec::BitVec::sub"))
        };
        let wrapping = operation("bitvec::BitVec::sub", MASK_SUB).or_else(|| operation("bitvec::BitVec::add", MASK_ADD));
        let (statement, proof) = match wrapping.as_ref().map(|(args, sub)| (args.as_slice(), *sub)) {
            Some(([_, a, b], subtracts)) => {
                let (Some(a_s), Some(b_s)) = (self.elab.spell_term_source(self.cx, a), self.elab.spell_term_source(self.cx, b)) else {
                    return Ok(false);
                };
                if self.word_at(w.to_string(), a)?.is_none() || self.word_at(w.to_string(), b)?.is_none() {
                    return Ok(false);
                }
                let (a_value, b_value) = (format!("bitvec::BitVec::toNat({a_s})"), format!("bitvec::BitVec::toNat({b_s})"));
                let (wrapped, lemma) = if subtracts {
                    (format!("nat::Nat::sub({}, {b_value})", add(&a_value, &(1i128 << width).to_string())), MASK_SUB)
                } else {
                    (add(&a_value, &b_value), MASK_ADD)
                };
                (format!("{value} = nat::Nat::mod({wrapped}, {power})"), format!("{lemma}({k}, {}, {a_s}, {b_s})", width - k))
            }
            _ => {
                if self.word_at(w.to_string(), x)?.is_none() {
                    return Ok(false);
                }
                (format!("{value} = nat::Nat::mod(bitvec::BitVec::toNat({xs}), {power})"), format!("{MASK}({w}, {k}, {xs})"))
            }
        };
        if !self.bridges.iter().any(|(_, other, _)| other == &statement) {
            self.bridges.push((format!("__bv_mask{}", self.bridges.len()), statement, proof));
        }
        Ok(true)
    }

    /// A word shifted right by a numeral, `x >> k`, is the quotient of
    /// `x` by `2^k`: its leaf gets the two bounds `q * 2^k <= x` and
    /// `x < q * 2^k + 2^k`, and `x` is a word of its own, so a midpoint
    /// `lo + ((hi - lo) >> 1)` reads as one. Only where
    /// `bitvec_shift_nat` is loaded, which states them.
    fn shift_right_value(&mut self, w: &str, word: &Rc<Term>, spelled: &str) -> Result<(), String> {
        const LE: &str = "bitvec_shift_nat::BitVec::toNat_shift_right_le";
        const LT: &str = "bitvec_shift_nat::BitVec::toNat_shift_right_lt";
        let Some(args) = named_args(self.elab, word, "bitvec::BitVec::shift_right") else { return Ok(()) };
        let [_, x, count] = args.as_slice() else { return Ok(()) };
        let Some(k) = self.literal(count).filter(|k| *k < 127) else { return Ok(()) };
        if self.elab.key_of(LE).is_none() {
            return Ok(());
        }
        let Some(xs) = self.elab.spell_term_source(self.cx, x) else { return Ok(()) };
        if self.word_at(w.to_string(), x)?.is_none() {
            return Ok(());
        }
        let power = (1i128 << k).to_string();
        let quotient = mul(&format!("bitvec::BitVec::toNat({spelled})"), &power);
        let value = format!("bitvec::BitVec::toNat({xs})");
        for (statement, lemma) in [(le(&quotient, &value), LE), (lt(&value, &add(&quotient, &power)), LT)] {
            if !self.bridges.iter().any(|(_, other, _)| other == &statement) {
                self.bridges.push((format!("__bv_shifted{}", self.bridges.len()), statement, format!("{lemma}({w}, {xs}, {k})")));
            }
        }
        Ok(())
    }

    /// A word shifted left by a numeral at a literal width, `x << k`, is
    /// `x` scaled by `2^k` modulo `2^w` (`toNat_shift_left_mod`;
    /// issues/u64-nat-bridge.md): a bound on `x` that rules the wrap out,
    /// `8 * g + 8 < U64_MOD`, makes it `8 * x`, and `x` is a word of its own.
    /// No side condition: the wrap is a case of the remainder's quotient.
    fn shift_left_value(&mut self, w: &str, word: &Rc<Term>, spelled: &str) -> Result<(), String> {
        const MOD: &str = "bitvec_shift_nat::BitVec::toNat_shift_left_mod";
        let Some(args) = named_args(self.elab, word, "bitvec::BitVec::shift_left") else { return Ok(()) };
        let [_, x, count] = args.as_slice() else { return Ok(()) };
        let Some(k) = self.literal(count).filter(|k| *k < 127) else { return Ok(()) };
        let Some(width) = w.parse::<u32>().ok().filter(|width| *width < 127) else { return Ok(()) };
        if self.elab.key_of(MOD).is_none() {
            return Ok(());
        }
        let Some(xs) = self.elab.spell_term_source(self.cx, x) else { return Ok(()) };
        if self.word_at(w.to_string(), x)?.is_none() {
            return Ok(());
        }
        let scaled = mul(&format!("bitvec::BitVec::toNat({xs})"), &(1i128 << k).to_string());
        let statement = format!("bitvec::BitVec::toNat({spelled}) = nat::Nat::mod({scaled}, {})", 1i128 << width);
        if !self.bridges.iter().any(|(_, other, _)| other == &statement) {
            self.bridges.push((format!("__bv_shifted{}", self.bridges.len()), statement, format!("{MOD}({w}, {xs}, {k})")));
        }
        Ok(())
    }

    /// A field packed under a shift, `(a << k) | b` at a literal width of
    /// at least `k`: the or adds unless `b` reaches `2^k`, stated as that
    /// disjunction (`toNat_shift_left_bor_or`), which `omega` splits only
    /// where it needs to, so a lane bound `b < 8` makes `(g << 3) | b` the
    /// sum `toNat(g << 3) + toNat(b)`. Both operands are words of their own.
    fn packed_value(&mut self, w: &str, word: &Rc<Term>, spelled: &str) -> Result<(), String> {
        const OR: &str = "bitvec_shift_nat::BitVec::toNat_shift_left_bor_or";
        let Some(args) = named_args(self.elab, word, "bitvec::BitVec::bor") else { return Ok(()) };
        let [_, a, b] = args.as_slice() else { return Ok(()) };
        let Some(shifted) = named_args(self.elab, a, "bitvec::BitVec::shift_left") else { return Ok(()) };
        let [_, x, count] = shifted.as_slice() else { return Ok(()) };
        let Some(width) = w.parse::<i128>().ok().filter(|width| *width < 127) else { return Ok(()) };
        let Some(k) = self.literal(count).filter(|k| *k <= width) else { return Ok(()) };
        if self.elab.key_of(OR).is_none() {
            return Ok(());
        }
        let (Some(a_s), Some(b_s), Some(xs)) =
            (self.elab.spell_term_source(self.cx, a), self.elab.spell_term_source(self.cx, b), self.elab.spell_term_source(self.cx, x))
        else {
            return Ok(());
        };
        if self.word_at(w.to_string(), a)?.is_none() || self.word_at(w.to_string(), b)?.is_none() {
            return Ok(());
        }
        let b_value = format!("bitvec::BitVec::toNat({b_s})");
        let statement = format!("logic::Or<{}, bitvec::BitVec::toNat({spelled}) = {}>",
            le(&(1i128 << k).to_string(), &b_value), add(&format!("bitvec::BitVec::toNat({a_s})"), &b_value));
        if !self.bridges.iter().any(|(_, other, _)| other == &statement) {
            self.bridges.push((format!("__bv_packed{}", self.bridges.len()), statement, format!("{OR}({k}, {}, {xs}, {b_s})", width - k)));
        }
        Ok(())
    }

    /// A value word kept as an atom (§5.1), `ofNat(c)` at a literal width
    /// whose fit failed, is read through its wrap, `c % 2^w`
    /// (`toNat_ofNat_mod`): `xs.len_u64()` with no bound on the length is
    /// still at most the length, and the length itself under one.
    fn value_wrap(&mut self, w: &str, word: &Rc<Term>, spelled: &str) -> Result<(), String> {
        const MOD: &str = "bitvec_nat::BitVec::toNat_ofNat_mod";
        let Some(width) = w.parse::<u32>().ok().filter(|width| *width < 127) else { return Ok(()) };
        let Shape::Value("ofNat_row", c) = self.shape(word) else { return Ok(()) };
        if self.elab.key_of(MOD).is_none() {
            return Ok(());
        }
        let c_source = nat_term_source(self.elab, self.cx, &c)?;
        let statement = format!("bitvec::BitVec::toNat({spelled}) = nat::Nat::mod({c_source}, {})", 1i128 << width);
        if !self.bridges.iter().any(|(_, other, _)| other == &statement) {
            self.bridges.push((format!("__bv_wrap{}", self.bridges.len()), statement, format!("{MOD}({w}, {c_source})")));
        }
        Ok(())
    }

    /// A word widened by zeros, `x.zero_extend(e)`, has `x`'s value: a
    /// byte read and compared as a `u64` (`b.zero_extend(56) < 0x80`) is
    /// the byte's own comparison. Its leaf gets that equation, and `x` is a
    /// word of its own at its width.
    fn zero_extend_value(&mut self, word: &Rc<Term>, spelled: &str) -> Result<(), String> {
        // A widening cast (`↑b`, `BitVec::widen_8_64(b)`) is a zero
        // extension by its edge's fixed width.
        const WIDENINGS: [(&str, u32, u32); 6] = [
            ("bitvec::BitVec::widen_8_16", 8, 8), ("bitvec::BitVec::widen_8_32", 8, 24), ("bitvec::BitVec::widen_8_64", 8, 56),
            ("bitvec::BitVec::widen_16_32", 16, 16), ("bitvec::BitVec::widen_16_64", 16, 48), ("bitvec::BitVec::widen_32_64", 32, 32),
        ];
        let (ns, es, x) = if let Some(args) = named_args(self.elab, word, "bitvec::BitVec::zero_extend") {
            let [n, extra, x] = args.as_slice() else { return Ok(()) };
            let (Ok(ns), Ok(es)) = (nat_term_source(self.elab, self.cx, n), nat_term_source(self.elab, self.cx, extra)) else {
                return Ok(());
            };
            let ns = self.literal(n).map(|n| n.to_string()).unwrap_or(ns);
            (ns, es, (*x).clone())
        } else if let Some((args, n, extra)) =
            WIDENINGS.iter().find_map(|(name, n, extra)| named_args(self.elab, word, name).map(|args| (args, *n, *extra)))
        {
            let [x] = args.as_slice() else { return Ok(()) };
            (n.to_string(), extra.to_string(), (*x).clone())
        } else {
            return Ok(());
        };
        let Some(xs) = self.elab.spell_term_source(self.cx, &x) else {
            return Ok(());
        };
        let width = ns.clone();
        let x = &x;
        if self.word_at(width, x)?.is_none() {
            return Ok(());
        }
        let statement = format!("bitvec::BitVec::toNat({spelled}) = bitvec::BitVec::toNat({xs})");
        if !self.bridges.iter().any(|(_, other, _)| other == &statement) {
            self.bridges.push((format!("__bv_widened{}", self.bridges.len()), statement, format!("bitvec::BitVec::concat_zero_toNat({ns}, {es}, {xs})")));
        }
        Ok(())
    }

    /// A leaf's value from the fact that states it, if one does.
    fn defined_kind(&mut self, spelled: &str) -> Result<Kind, String> {
        let Some((proof, value)) = self.defined.get(spelled).cloned() else {
            return Ok(Kind::Leaf);
        };
        if !self.defining.insert(spelled.to_string()) {
            return Ok(Kind::Leaf);
        }
        let read = nat_term_source(self.elab, self.cx, &value).and_then(|source| Ok((source, self.nat(&value)?)));
        self.defining.remove(spelled);
        let (source, syn) = read?;
        Ok(Kind::Defined(proof, source, syn))
    }

    /// How a word is taken apart: by its own head, or by the head its
    /// definition steps to (§3), or a destructor of a value built in place
    /// (`Span(lo := x + 1, …).lo`, which a goal read through a match on a
    /// constructor has) by what it projects. A local is a leaf.
    fn shape(&self, word: &Rc<Term>) -> Shape {
        if let Some(shape) = self.known(word) {
            return shape;
        }
        if matches!(crate::spelling::app_spine(word).0, Term::Var(_)) {
            return Shape::Leaf;
        }
        // A quotient or remainder is known by its laws (`division_value`);
        // its long division steps to nothing the walk takes apart.
        // So are a left shift and an or (`shift_left_value`, `packed_value`).
        if ["bitvec_div::BitVec::udiv", "bitvec_div::BitVec::urem", "bitvec::BitVec::shift_left", "bitvec::BitVec::bor"]
            .iter()
            .any(|name| named_args(self.elab, word, name).is_some())
        {
            return Shape::Leaf;
        }
        let oracle = self.elab.goal_oracle();
        oracle
            .unfold_to(&self.cx.gamma, word, Unfold::WordShape, |reduct| {
                if matches!(reduct, Term::Var(_)) {
                    return Some(Shape::Alias(Rc::new(reduct)));
                }
                self.known(&Rc::new(reduct))
            })
            .unwrap_or(Shape::Leaf)
    }

    /// A stated word that is another spelling of a local (§ [`Shape::Alias`]):
    /// a fact about `s.len()` is a fact about `n`.
    fn alias(&self, word: &Rc<Term>) -> Option<Shape> {
        if !matches!(crate::spelling::app_spine(word).0, Term::GlobalTm { .. }) {
            return None;
        }
        self.elab.goal_oracle().unfold_to(&self.cx.gamma, word, Unfold::WordShape, |reduct| {
            matches!(reduct, Term::Var(_)).then(|| Shape::Alias(Rc::new(reduct)))
        })
    }

    fn known(&self, word: &Rc<Term>) -> Option<Shape> {
        for (name, add) in [("bitvec::BitVec::add", true), ("bitvec::BitVec::sub", false)] {
            if let Some(args) = named_args(self.elab, word, name)
                && let [_, a, b] = args.as_slice()
            {
                let (a, b) = (Rc::clone(a), Rc::clone(b));
                return Some(if add { Shape::Add(a, b) } else { Shape::Sub(a, b) });
            }
        }
        if let Some(args) = named_args(self.elab, word, "bitvec::BitVec::ofNat")
            && let [_, c] = args.as_slice()
        {
            return Some(Shape::Value("ofNat_row", Rc::clone(c)));
        }
        if let Some(args) = named_args(self.elab, word, "bitvec_nat::word_of_nat")
            && let [_, c] = args.as_slice()
        {
            return Some(Shape::Value("word_of_nat_row", Rc::clone(c)));
        }
        for name in ["bitvec::BitVec::take_low", "bitvec::BitVec::drop_low"] {
            if let Some(args) = named_args(self.elab, word, name)
                && let [n, m, x] = args.as_slice()
            {
                return Some(Shape::Split(Rc::clone(n), Rc::clone(m), Rc::clone(x), name.ends_with("take_low")));
            }
        }
        None
    }
}

enum Shape {
    Split(Rc<Term>, Rc<Term>, Rc<Term>, bool),
    Add(Rc<Term>, Rc<Term>),
    Sub(Rc<Term>, Rc<Term>),
    /// `ofNat(c)` or `word_of_nat(n, c)`, with the lemma that reads it back.
    Value(&'static str, Rc<Term>),
    /// A call whose definition steps to a local (`s.len()` of a `Bytes(n)`
    /// is `n`): another spelling of that local's word, joined to it by a
    /// `refl` bridge, so two such calls at different receivers are one atom.
    Alias(Rc<Term>),
    Leaf,
}

// ---------------------------------------------------------------------------
// Forms, bounds, and the source that states them.

/// `c₁ * a₁ + (… + k)`: literal coefficients over atoms in index order,
/// zero coefficients left out.
#[derive(Clone, Default, PartialEq)]
pub(crate) struct Form {
    pub(crate) terms: Vec<(usize, i128)>,
    pub(crate) k: i128,
}

impl Form {
    pub(crate) fn atom(i: usize) -> Form {
        Form { terms: vec![(i, 1)], k: 0 }
    }
    pub(crate) fn is_zero(&self) -> bool {
        self.terms.is_empty() && self.k == 0
    }
}

/// Where a word's bound comes from (§2).
#[derive(Clone, Copy)]
enum BoundFrom {
    /// Its `toNat` is below `2^n`: every leaf's range.
    Range,
    /// Proved by `omega`: side condition `i`.
    Obligation(usize),
    /// Its parent `add`'s bound and its sibling's sign.
    AddParent { parent: usize, left: bool },
    /// Its parent `sub`'s no-borrow and the minuend's bound.
    SubParent { parent: usize },
    /// A fact in scope that bounds its value by a literal: stated bound `i`.
    Stated(usize),
}

/// A fact in scope `x < k` (or `x <= k`, `strict` false) with `k` a literal.
#[derive(Clone)]
struct StatedBound {
    fact: String,
    strict: bool,
    x: String,
    syn: NatSyn,
    k: i128,
}

impl StatedBound {
    /// Whether `k` is within a word of `width` bits: `x < 2^width` follows.
    fn fits(&self, width: &str) -> bool {
        let Ok(width) = width.parse::<u32>() else { return false };
        if width >= 127 {
            return true;
        }
        let top = 1i128 << width;
        if self.strict { self.k <= top } else { self.k < top }
    }
}

/// The literal bounds facts in scope state: `x < k` or `x <= k`.
fn stated_bounds(walk: &mut Walk, facts: &[(String, Type)]) -> Vec<StatedBound> {
    let mut out = Vec::new();
    for (name, ty) in facts {
        let Type::El { tm, .. } = ty else { continue };
        for (relation, strict) in [("nat::Nat::Lt", true), ("nat::Nat::Le", false)] {
            if let Some(args) = named_args(walk.elab, tm, relation)
                && let [x, k] = args.as_slice()
                && let Some(k) = walk.literal(k)
                && let Ok(source) = nat_term_source(walk.elab, walk.cx, x)
                && integer_source(&source).is_none()
                && let Ok(syn) = walk.nat(x)
            {
                out.push(StatedBound { fact: name.clone(), strict, x: source, syn, k });
            }
        }
    }
    out
}

struct Emitter<'w, 'a> {
    walk: &'w Walk<'a>,
    /// Bounds the facts in scope state (`BoundFrom::Stated`).
    stated: Vec<StatedBound>,
    /// Per node, `P` and `Q` of its fact `toNat + Q = P`.
    forms: Vec<(Form, Form)>,
    parents: Vec<Vec<usize>>,
    /// Per node, what its bound is proved from, once planned.
    bound_from: Vec<Option<BoundFrom>>,
    /// Per `sub` node, its no-borrow side condition.
    fits: HashMap<usize, usize>,
    obligations: Vec<Obligation>,
    /// The word each side condition came from.
    obligation_nodes: Vec<usize>,
    /// Obligation `i`'s projection out of the bundle.
    paths: Vec<String>,
    emitted: HashSet<String>,
    lines: Vec<String>,
}

pub(crate) fn merge_forms(f: &Form, g: &Form) -> Form {
    let mut terms: Vec<(usize, i128)> = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < f.terms.len() || j < g.terms.len() {
        match (f.terms.get(i), g.terms.get(j)) {
            (Some(&(a, c)), Some(&(b, d))) if a == b => {
                terms.push((a, c + d));
                i += 1;
                j += 1;
            }
            (Some(&(a, c)), Some(&(b, _))) if a < b => {
                terms.push((a, c));
                i += 1;
            }
            (Some(&(a, c)), None) => {
                terms.push((a, c));
                i += 1;
            }
            (_, Some(&(b, d))) => {
                terms.push((b, d));
                j += 1;
            }
            (None, None) => unreachable!(),
        }
    }
    Form { terms, k: f.k + g.k }
}

impl<'w, 'a> Emitter<'w, 'a> {
    fn new(walk: &'w Walk<'a>, stated: &[StatedBound]) -> Self {
        let mut forms: Vec<(Form, Form)> = Vec::new();
        let mut parents = vec![Vec::new(); walk.nodes.len()];
        for (i, node) in walk.nodes.iter().enumerate() {
            let pq = match &node.kind {
                Kind::Leaf => (Form::atom(walk.atom_index[&format!("bitvec::BitVec::toNat({})", node.word)]), Form::default()),
                Kind::Value(_, _, syn) | Kind::Defined(_, _, syn) => (Self::syn_form(&forms, syn), Form::default()),
                Kind::Add(a, b) => {
                    parents[*a].push(i);
                    parents[*b].push(i);
                    (merge_forms(&forms[*a].0, &forms[*b].0), merge_forms(&forms[*a].1, &forms[*b].1))
                }
                Kind::Sub(a, b) => {
                    parents[*a].push(i);
                    parents[*b].push(i);
                    (merge_forms(&forms[*a].0, &forms[*b].1), merge_forms(&forms[*a].1, &forms[*b].0))
                }
            };
            forms.push(pq);
        }
        Emitter {
            walk,
            stated: stated.to_vec(),
            forms,
            parents,
            bound_from: vec![None; walk.nodes.len()],
            fits: HashMap::new(),
            obligations: Vec::new(),
            obligation_nodes: Vec::new(),
            paths: Vec::new(),
            emitted: HashSet::new(),
            lines: Vec::new(),
        }
    }

    fn syn_form(forms: &[(Form, Form)], syn: &NatSyn) -> Form {
        match syn {
            NatSyn::Lit(v) => Form { terms: Vec::new(), k: *v },
            NatSyn::Atom(i) => Form::atom(*i),
            NatSyn::Add(x, y, _, _) => merge_forms(&Self::syn_form(forms, x), &Self::syn_form(forms, y)),
            NatSyn::Scale(k, _, x, _) => {
                let f = Self::syn_form(forms, x);
                Form { terms: f.terms.iter().map(|&(a, c)| (a, c * k)).collect(), k: f.k * k }
            }
            NatSyn::Word(n) => forms[*n].0.clone(),
        }
    }

    fn atom(&self, i: usize) -> String {
        format!("({})", self.walk.atoms[i])
    }

    /// A form as source, nested exactly as the `form_*` lemmas build it.
    fn spell(&self, f: &Form) -> String {
        let mut out = f.k.to_string();
        for &(a, c) in f.terms.iter().rev() {
            out = add(&mul(&c.to_string(), &self.atom(a)), &out);
        }
        out
    }

    /// A form as a refusal quotes it: `c₁ * a₁ + (… + k)`.
    fn shown(&self, f: &Form) -> String {
        let mut out = f.k.to_string();
        for &(a, c) in f.terms.iter().rev() {
            out = format!("{c} * {} + ({out})", self.atom(a));
        }
        out
    }

    /// `(F) + (G) = (merge)`, one `form_*` step per atom.
    fn merge_proof(&self, f: &Form, g: &Form) -> String {
        let rest = |f: &Form| Form { terms: f.terms[1..].to_vec(), k: f.k };
        match (f.terms.first(), g.terms.first()) {
            (None, None) => "refl".into(),
            (Some(&(a, c)), Some(&(b, d))) if a == b => {
                let (x, y) = (rest(f), rest(g));
                let r = merge_forms(&x, &y);
                format!("trans(bitvec_omega::form_step({c}, {d}, {}, {}, {}), @cong(λ (__bv_t: Nat) => {}, {}, {}, {}))",
                    self.atom(a), self.spell(&x), self.spell(&y), add(&mul(&(c + d).to_string(), &self.atom(a)), "__bv_t"), add(&self.spell(&x), &self.spell(&y)), self.spell(&r), self.merge_proof(&x, &y))
            }
            (Some(&(a, c)), next) if next.is_none_or(|&(b, _)| a < b) => {
                let x = rest(f);
                let r = merge_forms(&x, g);
                format!("trans(bitvec_omega::form_left({c}, {}, {}, {}), @cong(λ (__bv_t: Nat) => {}, {}, {}, {}))",
                    self.atom(a), self.spell(&x), self.spell(g), add(&mul(&c.to_string(), &self.atom(a)), "__bv_t"), add(&self.spell(&x), &self.spell(g)), self.spell(&r), self.merge_proof(&x, g))
            }
            (_, Some(&(b, d))) => {
                let y = rest(g);
                let r = merge_forms(f, &y);
                format!("trans(bitvec_omega::form_right({}, {d}, {}, {}), @cong(λ (__bv_t: Nat) => {}, {}, {}, {}))",
                    self.spell(f), self.atom(b), self.spell(&y), add(&mul(&d.to_string(), &self.atom(b)), "__bv_t"), add(&self.spell(f), &self.spell(&y)), self.spell(&r), self.merge_proof(f, &y))
            }
            _ => unreachable!(),
        }
    }

    /// `k * (F) = (scaled)`.
    fn scale_proof(&self, k: i128, f: &Form) -> String {
        match f.terms.first() {
            None => "refl".into(),
            Some(&(a, c)) => {
                let x = Form { terms: f.terms[1..].to_vec(), k: f.k };
                let r = Form { terms: x.terms.iter().map(|&(b, d)| (b, d * k)).collect(), k: x.k * k };
                format!("trans(bitvec_omega::form_scale({k}, {c}, {}, {}), @cong(λ (__bv_t: Nat) => {}, {}, {}, {}))",
                    self.atom(a), self.spell(&x), add(&mul(&(k * c).to_string(), &self.atom(a)), "__bv_t"), mul(&k.to_string(), &self.spell(&x)), self.spell(&r), self.scale_proof(k, &x))
            }
        }
    }

    /// `c = (F)` for a Nat inside `ofNat(…)`.
    fn reify(&mut self, syn: &NatSyn, source: &str) -> String {
        match syn {
            NatSyn::Lit(_) => "refl".into(),
            NatSyn::Atom(i) => format!("bitvec_omega::form_atom({})", self.atom(*i)),
            NatSyn::Word(w) => self.fact(*w),
            NatSyn::Add(x, y, xs, ys) => {
                let (fx, fy) = (Self::syn_form(&self.forms, x), Self::syn_form(&self.forms, y));
                let (px, py) = (self.reify(x, xs), self.reify(y, ys));
                let _ = source;
                format!("trans(trans(@cong(λ (__bv_t: Nat) => {}, {xs}, {}, {px}), @cong(λ (__bv_t: Nat) => {}, {ys}, {}, {py})), {})",
                    add("__bv_t", ys), self.spell(&fx), add(&self.spell(&fx), "__bv_t"), self.spell(&fy), self.merge_proof(&fx, &fy))
            }
            NatSyn::Scale(k, on_left, x, xs) => {
                let fx = Self::syn_form(&self.forms, x);
                let px = self.reify(x, xs);
                let left = format!("trans(@cong(λ (__bv_t: Nat) => {}, {xs}, {}, {px}), {})", mul(&k.to_string(), "__bv_t"), self.spell(&fx), self.scale_proof(*k, &fx));
                if *on_left { left } else { format!("trans(nat::Nat::mul_comm({xs}, {k}), {left})") }
            }
        }
    }

    fn top(&self, n: usize) -> String {
        format!("nat::Nat::pow(2, {})", self.walk.nodes[n].width)
    }

    fn obligation(&mut self, n: usize, statement: String, shown: String, why: String, closed: bool) -> usize {
        let word = self.walk.nodes[n].word.clone();
        self.obligations.push(Obligation { statement, shown, why, closed, probe: None, atoms: Vec::new(), word });
        self.obligation_nodes.push(n);
        self.obligations.len() - 1
    }

    /// The words under `n` (`n` included) taken apart: its operands, and the
    /// words its value's Nat reads.
    fn below(&self, n: usize, out: &mut Vec<usize>) {
        if self.walk.nodes[n].is_leaf() && !matches!(self.walk.nodes[n].kind, Kind::Defined(..)) || out.contains(&n) {
            return;
        }
        out.push(n);
        match &self.walk.nodes[n].kind {
            Kind::Add(a, b) | Kind::Sub(a, b) => {
                self.below(*a, out);
                self.below(*b, out);
            }
            Kind::Value(_, _, syn) | Kind::Defined(_, _, syn) => self.syn_words(syn, out),
            Kind::Leaf => {}
        }
    }

    fn syn_words(&self, syn: &NatSyn, out: &mut Vec<usize>) {
        match syn {
            NatSyn::Add(x, y, _, _) => {
                self.syn_words(x, out);
                self.syn_words(y, out);
            }
            NatSyn::Scale(_, _, x, _) => self.syn_words(x, out),
            NatSyn::Word(w) => self.below(*w, out),
            _ => {}
        }
    }

    /// Each side condition's words to keep as atoms should it fail (§5.1):
    /// the innermost words under its own (itself included) that
    /// `mentioned` holds of, those a fact in scope bounds. A word no fact
    /// mentions would be known by its range alone, so none is kept, except
    /// `ofNat(c)` of a non-literal `c`: kept, it is read through its wrap
    /// (`value_wrap`), which says more than its range.
    fn choose_atoms(&mut self, mentioned: &dyn Fn(usize) -> bool) {
        let wraps = |m: usize| matches!(&self.walk.nodes[m].kind, Kind::Value("ofNat_row", _, syn) if !matches!(syn, NatSyn::Lit(_)));
        let mentioned = |m: usize| mentioned(m) || wraps(m);
        for i in 0..self.obligations.len() {
            let n = self.obligation_nodes[i];
            let mut under = Vec::new();
            self.below(n, &mut under);
            let kept: Vec<usize> = under.iter().copied()
                .filter(|&m| !matches!(self.walk.nodes[m].kind, Kind::Defined(..)) && mentioned(m))
                .filter(|&m| {
                    let mut inner = Vec::new();
                    self.below(m, &mut inner);
                    !inner.iter().any(|&k| k != m && !matches!(self.walk.nodes[k].kind, Kind::Defined(..)) && mentioned(k))
                })
                .collect();
            self.obligations[i].atoms = kept.iter().map(|&m| self.walk.nodes[m].word.clone()).collect();
        }
    }

    /// Whether a Nat's syntax reads the word `n`.
    fn syn_reads(syn: &NatSyn, n: usize) -> bool {
        match syn {
            NatSyn::Add(x, y, _, _) => Self::syn_reads(x, n) || Self::syn_reads(y, n),
            NatSyn::Scale(_, _, x, _) => Self::syn_reads(x, n),
            NatSyn::Word(w) => *w == n,
            _ => false,
        }
    }

    /// Where `n`'s bound comes from: a parent when one passes it down, the
    /// range when `n` is a leaf, else `omega` at `n` itself.
    fn plan_bound(&mut self, n: usize, seen: &mut HashSet<usize>) {
        if self.bound_from[n].is_some() {
            return;
        }
        let from = if matches!(self.walk.nodes[n].kind, Kind::Leaf | Kind::Defined(..)) {
            BoundFrom::Range
        } else if let Some(from) = self.parents[n].iter().find_map(|&p| match self.walk.nodes[p].kind {
            Kind::Add(a, _) if !self.bound_depends_on(p, n) => Some(BoundFrom::AddParent { parent: p, left: a == n }),
            Kind::Sub(a, b) if b == n && !self.bound_depends_on(a, n) => Some(BoundFrom::SubParent { parent: p }),
            _ => None,
        }) {
            from
        } else if let Some(i) = self.stated.iter().position(|b| {
            let (p, q) = &self.forms[n];
            // Not a bound stated of `n` itself: reading it would need
            // `n`'s fact, which needs this bound (`h: (j + 16).toNat() < 64`
            // says nothing about whether `j + 16` wrapped).
            q.is_zero() && Self::syn_form(&self.forms, &b.syn) == *p && b.fits(&self.walk.nodes[n].width)
                && !Self::syn_reads(&b.syn, n)
        }) {
            BoundFrom::Stated(i)
        } else {
            let (p, q) = self.forms[n].clone();
            let statement = lt(&self.spell(&p), &add(&self.top(n), &self.spell(&q)));
            let shown = format!("{} < {} + ({})", self.shown(&p), self.top(n), self.shown(&q));
            let node = &self.walk.nodes[n];
            let why = if let Kind::Value(..) = node.kind {
                format!("`{}` does not fit {} bits", node.word, node.width)
            } else if let Kind::Add(..) = node.kind {
                format!("`{}` may overflow {} bits: {}", node.word, node.width, sum_wraps(&node.width))
            } else {
                format!("`{}` may overflow {} bits", node.word, node.width)
            };
            // Over no atoms, and `2^n` a literal power: at an open width
            // `omega` proves it, from a leaf's range.
            let closed = p.terms.is_empty() && q.terms.is_empty() && node.width.parse::<u64>().is_ok();
            BoundFrom::Obligation(self.obligation(n, statement, shown, why, closed))
        };
        self.bound_from[n] = Some(from);
        match from {
            BoundFrom::AddParent { parent, left } => {
                self.plan_bound(parent, seen);
                if let Kind::Add(a, b) = self.walk.nodes[parent].kind {
                    self.plan(if left { b } else { a }, seen);
                }
            }
            BoundFrom::SubParent { parent } => {
                self.plan(parent, seen);
                if let Kind::Sub(a, _) = self.walk.nodes[parent].kind {
                    self.plan_bound(a, seen);
                }
            }
            _ => {}
        }
    }

    /// Bounds are shared with word nodes. Passing a subtraction's bound
    /// from its minuend can otherwise make a cycle, as in `w.sub(w)` or
    /// `w.add(w).sub(w)`. Reject the edge that would close that cycle;
    /// an independent bound (a stated fact or an obligation) is needed.
    fn bound_depends_on(&self, mut from: usize, target: usize) -> bool {
        loop {
            if from == target {
                return true;
            }
            match self.bound_from[from] {
                Some(BoundFrom::AddParent { parent, .. }) => from = parent,
                Some(BoundFrom::SubParent { parent }) => {
                    let Kind::Sub(a, _) = self.walk.nodes[parent].kind else { unreachable!() };
                    from = a;
                }
                _ => return false,
            }
        }
    }

    /// Plan every side condition `n`'s fact and sign depend on.
    fn plan(&mut self, n: usize, seen: &mut HashSet<usize>) {
        if !seen.insert(n) {
            return;
        }
        match self.walk.nodes[n].kind.clone() {
            Kind::Leaf => {}
            Kind::Defined(_, _, syn) => self.plan_syn(&syn, seen),
            Kind::Value(_, _, syn) => {
                self.plan_bound(n, seen);
                self.plan_syn(&syn, seen);
            }
            Kind::Add(a, b) => {
                self.plan_bound(n, seen);
                self.plan(a, seen);
                self.plan(b, seen);
            }
            Kind::Sub(a, b) => {
                let (p, q) = self.forms[n].clone();
                let statement = le(&self.spell(&q), &self.spell(&p));
                let shown = format!("{} <= {}", self.shown(&q), self.shown(&p));
                let why = format!("`{}` may borrow", self.walk.nodes[n].word);
                let closed = p.terms.is_empty() && q.terms.is_empty();
                let i = self.obligation(n, statement, shown, why, closed);
                self.fits.insert(n, i);
                self.plan(a, seen);
                self.plan(b, seen);
            }
        }
    }

    fn plan_syn(&mut self, syn: &NatSyn, seen: &mut HashSet<usize>) {
        match syn {
            NatSyn::Add(x, y, _, _) => {
                self.plan_syn(x, seen);
                self.plan_syn(y, seen);
            }
            NatSyn::Scale(_, _, x, _) => self.plan_syn(x, seen),
            NatSyn::Word(w) => self.plan(*w, seen),
            _ => {}
        }
    }

    fn emit(&mut self, name: String, line: String) -> String {
        if self.emitted.insert(name.clone()) {
            self.lines.push(line);
        }
        name
    }

    /// The two merges an `add`/`sub` node's lemma and bounds take.
    fn merges(&mut self, n: usize) -> (String, String) {
        let (mp, mq) = (format!("__bv_mp{n}"), format!("__bv_mq{n}"));
        if self.emitted.contains(&mp) {
            return (mp, mq);
        }
        let (ap, aq, bp, bq, sub) = match self.walk.nodes[n].kind {
            Kind::Add(a, b) => (self.forms[a].0.clone(), self.forms[a].1.clone(), self.forms[b].0.clone(), self.forms[b].1.clone(), false),
            Kind::Sub(a, b) => (self.forms[a].0.clone(), self.forms[a].1.clone(), self.forms[b].0.clone(), self.forms[b].1.clone(), true),
            _ => unreachable!(),
        };
        let (p, q) = self.forms[n].clone();
        let (pl, pr, ql, qr) = if sub { (&ap, &bq, &aq, &bp) } else { (&ap, &bp, &aq, &bq) };
        let line = format!("have {mp}: ({} = {}) = {};", add(&self.spell(pl), &self.spell(pr)), self.spell(&p), self.merge_proof(pl, pr));
        self.emit(mp.clone(), line);
        let line = format!("have {mq}: ({} = {}) = {};", add(&self.spell(ql), &self.spell(qr)), self.spell(&q), self.merge_proof(ql, qr));
        self.emit(mq.clone(), line);
        (mp, mq)
    }

    /// `n`'s fact: `n.toNat() + Q = P`.
    fn fact(&mut self, n: usize) -> String {
        let name = format!("__bv_f{n}");
        if self.emitted.contains(&name) {
            return name;
        }
        let node = self.walk.nodes[n].clone();
        let (w, word) = (&node.width, &node.word);
        let (p, q) = self.forms[n].clone();
        let proof = match &node.kind {
            Kind::Leaf => format!("bitvec_omega::form_leaf(bitvec::BitVec::toNat({word}))"),
            Kind::Defined(given, v, syn) => {
                let r = self.reify(syn, v);
                format!("bitvec_omega::leaf_value(bitvec::BitVec::toNat({word}), {v}, {}, {given}, {r})", self.spell(&p))
            }
            Kind::Value(lemma, c, syn) => {
                let lemma = if *lemma == "ofNat_row" { "ofNat_form" } else { "word_of_nat_form" };
                let r = self.reify(syn, c);
                let b = self.bound(n);
                format!("bitvec_omega::{lemma}({w}, {c}, {}, {r}, {b})", self.spell(&p))
            }
            Kind::Add(a, b) | Kind::Sub(a, b) => {
                let (a, b) = (*a, *b);
                let (fa, fb) = (self.fact(a), self.fact(b));
                let (mp, mq) = self.merges(n);
                let args = format!("{w}, {}, {}, {}, {}, {}, {}, {}, {}, {fa}, {fb}, {mp}, {mq}",
                    self.walk.nodes[a].word, self.walk.nodes[b].word,
                    self.spell(&self.forms[a].1), self.spell(&self.forms[a].0), self.spell(&self.forms[b].1), self.spell(&self.forms[b].0),
                    self.spell(&q), self.spell(&p));
                if let Kind::Add(..) = node.kind {
                    format!("bitvec_omega::add_form({args}, {})", self.bound(n))
                } else {
                    format!("bitvec_omega::sub_form({args}, {})", self.paths[self.fits[&n]])
                }
            }
        };
        let line = format!("have {name}: ({} = {}) = {proof};", add(&format!("bitvec::BitVec::toNat({word})"), &self.spell(&q)), self.spell(&p));
        self.emit(name, line)
    }

    /// `P < 2^n + Q` for `n`.
    fn bound(&mut self, n: usize) -> String {
        let name = format!("__bv_b{n}");
        if self.emitted.contains(&name) {
            return name;
        }
        let top = self.top(n);
        let quad = |e: &Self, x: usize| format!("{}, {}", e.spell(&e.forms[x].0), e.spell(&e.forms[x].1));
        let proof = match self.bound_from[n].expect("every bound is planned before it is emitted") {
            BoundFrom::Range => {
                let f = self.fact(n);
                let (p, q) = &self.forms[n];
                format!("bitvec_omega::range({}, {}, {}, {}, {f})", self.walk.nodes[n].width, self.walk.nodes[n].word, self.spell(q), self.spell(p))
            }
            BoundFrom::Obligation(i) => self.paths[i].clone(),
            BoundFrom::Stated(i) => {
                let b = self.stated[i].clone();
                let hx = self.reify(&b.syn, &b.x);
                let lemma = if b.strict { "below_top" } else { "below_top_le" };
                format!("bitvec_omega::{lemma}({}, {}, {}, {top}, {}, {hx}, trivial)", b.x, self.spell(&self.forms[n].0), b.k, b.fact)
            }
            BoundFrom::AddParent { parent, left } => {
                let Kind::Add(a, b) = self.walk.nodes[parent].kind else { unreachable!() };
                let pb = self.bound(parent);
                let (mp, mq) = self.merges(parent);
                let other = self.sign(if left { b } else { a });
                format!("bitvec_omega::bound_{}({}, {}, {}, {top}, {mp}, {mq}, {pb}, {other})",
                    if left { "left" } else { "right" }, quad(self, a), quad(self, b), quad(self, parent))
            }
            BoundFrom::SubParent { parent } => {
                let Kind::Sub(a, b) = self.walk.nodes[parent].kind else { unreachable!() };
                let ab = self.bound(a);
                let (mp, mq) = self.merges(parent);
                format!("bitvec_omega::bound_sub({}, {}, {}, {top}, {mp}, {mq}, {}, {ab})",
                    quad(self, a), quad(self, b), quad(self, parent), self.paths[self.fits[&parent]])
            }
        };
        let (p, q) = &self.forms[n];
        let line = format!("have {name}: ({}) = {proof};", lt(&self.spell(p), &add(&top, &self.spell(q))));
        self.emit(name, line)
    }

    /// `Q <= P` for `n`, without its bound.
    fn sign(&mut self, n: usize) -> String {
        let name = format!("__bv_s{n}");
        if self.emitted.contains(&name) {
            return name;
        }
        let (p, q) = self.forms[n].clone();
        let proof = if q.is_zero() {
            "trivial".to_string()
        } else {
            match self.walk.nodes[n].kind {
                Kind::Sub(..) => self.paths[self.fits[&n]].clone(),
                Kind::Add(a, b) => {
                    let (sa, sb) = (self.sign(a), self.sign(b));
                    let (mp, mq) = self.merges(n);
                    format!("bitvec_omega::sign_add({}, {}, {}, {}, {}, {}, {mp}, {mq}, {sa}, {sb})",
                        self.spell(&self.forms[a].0), self.spell(&self.forms[a].1), self.spell(&self.forms[b].0), self.spell(&self.forms[b].1),
                        self.spell(&p), self.spell(&q))
                }
                _ => unreachable!("only a subtraction gives a word a nonzero `Q`"),
            }
        };
        let line = format!("have {name}: ({}) = {proof};", le(&self.spell(&q), &self.spell(&p)));
        self.emit(name, line)
    }
}

/// The side conditions a set of words needs, planned on a copy.
fn plan_for(walk: &Walk, stated: &[StatedBound], nodes: &[usize]) -> Vec<Obligation> {
    let mut e = Emitter::new(walk, stated);
    let mut seen = HashSet::new();
    for &n in nodes {
        e.plan(n, &mut seen);
    }
    e.obligations
}

/// What the goal's other side is, when the goal is a word's fact itself.
enum Target {
    /// `toNat(w) = r`, `r` of the fact's form `P` (its `Q` zero).
    Whole(NatSyn, String),
    /// `toNat(w) = a - b`, `a` of the form `P` and `b` of the form `Q`.
    Diff(NatSyn, String, NatSyn, String),
}

/// The goal as a word's fact, when it is one: `toNat(w) = r` (or `r =
/// toNat(w)`) where `r` reads as the forms the walk computed for `w`. The
/// goal's node, whether the equation is flipped, and `r`.
fn direct_goal(walk: &mut Walk, expected: &Type) -> Option<(usize, bool, Target)> {
    let Type::Id { ty, lhs, rhs, .. } = expected else { return None };
    if walk.elab.display_type(walk.cx, ty) != "Nat" {
        return None;
    }
    for (flipped, side, other) in [(false, lhs, rhs), (true, rhs, lhs)] {
        let Some(args) = named_args(walk.elab, side, "bitvec::BitVec::toNat") else { continue };
        let [_, word] = args.as_slice() else { continue };
        let Some(spelled) = walk.elab.spell_term_source(walk.cx, word) else { continue };
        let Some(&n) = walk.node_index.get(&spelled) else { continue };
        if matches!(walk.nodes[n].kind, Kind::Leaf) {
            continue;
        }
        let saved = walk.clone();
        let read = |walk: &mut Walk, t: &Rc<Term>| -> Option<(NatSyn, String)> {
            Some((walk.nat(t).ok()?, nat_term_source(walk.elab, walk.cx, t).ok()?))
        };
        let target = match named_args(walk.elab, other, "nat::Nat::sub").as_deref() {
            Some([a, b]) => read(walk, a).zip(read(walk, b)).map(|((sa, a), (sb, b))| Target::Diff(sa, a, sb, b)),
            _ => read(walk, other).map(|(syn, source)| Target::Whole(syn, source)),
        };
        let matches = target.as_ref().is_some_and(|target| {
            let e = Emitter::new(walk, &[]);
            let (p, q) = &e.forms[n];
            match target {
                Target::Whole(syn, _) => q.is_zero() && Emitter::syn_form(&e.forms, syn) == *p,
                Target::Diff(sa, _, sb, _) => Emitter::syn_form(&e.forms, sa) == *p && Emitter::syn_form(&e.forms, sb) == *q,
            }
        });
        if matches {
            return Some((n, flipped, target?));
        }
        *walk = saved;
    }
    None
}

/// Which constructor of `Bool` a term spells, if it spells one.
fn bool_flag(elab: &Elaborator, cx: &Cx, flag: &Rc<Term>) -> Option<bool> {
    let source = elab.spell_term_source(cx, flag)?;
    // The speller may use the bare constructor name. In particular,
    // `False` also names logic's empty type under these imports.
    let qualified = if source.contains("::") { source } else { format!("bool::{source}") };
    let (ind, ctor) = elab.lookup_ctor(&qualified)?;
    let boolean = elab.lookup_inductive("bool::Bool")?;
    (ind.tag == boolean.tag).then_some(ctor == 1)
}

/// A Boolean equation for an unsigned comparison, in either orientation.
fn comparison(elab: &Elaborator, cx: &Cx, ty: &Type) -> Option<(Vec<Rc<Term>>, bool, bool)> {
    let Type::Id { lhs, rhs, .. } = ty else { return None };
    for (flipped, side, flag) in [(false, lhs, rhs), (true, rhs, lhs)] {
        let Some(args) = named_args(elab, side, "bitvec::BitVec::unsigned_lt_bit") else { continue };
        if args.len() != 3 { continue; }
        if let Some(yes) = bool_flag(elab, cx, flag) {
            return Some((args.into_iter().cloned().collect(), yes, flipped));
        }
    }
    None
}

/// The Nat relation a comparison of two words states over their values.
#[derive(Clone, Copy)]
enum Relation {
    Lt,
    Le,
    Eq,
    Ne,
}

/// A fact in scope that compares two words, as the test that put it there
/// is written (issues/decreases-word-measures-by-hand.md): a Boolean test
/// `a.unsigned_lt_bit(b)`, `a.unsigned_le_bit(b)` or `a.eq_bit(b)` equal to
/// a constructor, either way round, or the proposition `a < b` or `a <= b`.
struct WordFact {
    /// The width and the two operands.
    args: Vec<Rc<Term>>,
    /// What it states of `toNat(a)` and `toNat(b)`, in that order unless
    /// `swapped`.
    relation: Relation,
    swapped: bool,
    /// The `bitvec_omega` lemma that reads it.
    lemma: &'static str,
    /// The fact's proof in the lemma's orientation.
    proof: String,
}

fn word_fact(elab: &Elaborator, cx: &Cx, name: &str, ty: &Type) -> Option<WordFact> {
    let three = |args: Vec<&Rc<Term>>| (args.len() == 3).then(|| args.into_iter().cloned().collect::<Vec<_>>());
    // An `if e: y = x` binder is `decide_true(P, bit)`, typed by the code of
    // its proposition: read it as the equation it decodes to.
    let decoded = crate::inductive::decoded(ty);
    let ty: &Type = match (&*decoded, ty) {
        (Type::Id { .. }, Type::El { .. }) => &decoded,
        _ => ty,
    };
    match ty {
        Type::Id { lhs, rhs, .. } => {
            for (flipped, side, flag) in [(false, lhs, rhs), (true, rhs, lhs)] {
                for test in ["unsigned_lt_bit", "unsigned_le_bit", "eq_bit"] {
                    let Some(args) = named_args(elab, side, &format!("bitvec::BitVec::{test}")).and_then(three) else { continue };
                    let Some(yes) = bool_flag(elab, cx, flag) else { continue };
                    let (relation, swapped, lemma) = match (test, yes) {
                        ("unsigned_lt_bit", true) => (Relation::Lt, false, "unsigned_true"),
                        ("unsigned_lt_bit", false) => (Relation::Le, true, "unsigned_false"),
                        ("unsigned_le_bit", true) => (Relation::Le, false, "unsigned_le_true"),
                        ("unsigned_le_bit", false) => (Relation::Lt, true, "unsigned_le_false"),
                        (_, true) => (Relation::Eq, false, "equal_true"),
                        (_, false) => (Relation::Ne, false, "equal_false"),
                    };
                    let proof = if flipped { format!("sym({name})") } else { name.to_string() };
                    return Some(WordFact { args, relation, swapped, lemma, proof });
                }
            }
            // A plain equation of words, `fill = 63`: their values are equal.
            let width = word_width(elab, cx, ty, lhs)?;
            Some(WordFact { args: vec![width, Rc::clone(lhs), Rc::clone(rhs)], relation: Relation::Eq, swapped: false, lemma: "toNat_of_eq", proof: name.to_string() })
        }
        Type::El { tm, .. } => {
            for (test, relation, lemma) in [("unsigned_lt", Relation::Lt, "unsigned_lt_prop"), ("unsigned_le", Relation::Le, "unsigned_le_prop")] {
                if let Some(args) = named_args(elab, tm, &format!("bitvec::BitVec::{test}")).and_then(three) {
                    return Some(WordFact { args, relation, swapped: false, lemma, proof: name.to_string() });
                }
            }
            negated_word_fact(elab, cx, name, ty)
        }
        _ => negated_word_fact(elab, cx, name, ty),
    }
}

/// The check that a window fits under a limit without a sum that may wrap
/// (`word_fits::window_fits`, issues/bv-omega-fits-through-wrapping-sum.md)
/// equal to a constructor, either way round: its three words, whether it
/// answered `True`, and the fact's proof as `window_fits(…) = c`. Read
/// through `window_fits_sound` (`base + len <= limit` as numbers) or
/// `window_fits_false` (`limit < base + len`), so a store's found proof
/// comes from the test the code runs. Only where the law is in scope.
fn window_check(elab: &Elaborator, cx: &Cx, name: &str, ty: &Type) -> Option<(Vec<Rc<Term>>, bool, String)> {
    let Type::Id { lhs, rhs, .. } = ty else { return None };
    for (flipped, side, flag) in [(false, lhs, rhs), (true, rhs, lhs)] {
        let Some(args) = named_args(elab, side, "word_fits::window_fits") else { continue };
        if args.len() != 3 { continue; }
        let Some(yes) = bool_flag(elab, cx, flag) else { continue };
        // Not inside `word_fits` before its laws exist.
        if elab.key_of(if yes { "word_fits::window_fits_sound" } else { "word_fits::window_fits_false" }).is_none() {
            return None;
        }
        let proof = if flipped { format!("sym({name})") } else { name.to_string() };
        return Some((args.into_iter().cloned().collect(), yes, proof));
    }
    None
}

/// A disequation of words, `d ≠ 0`, as `≠` of their values: a divisor's
/// test that a remainder's bound reads (`division_value`). A negated order,
/// `¬(a <= b)` or `¬(a < b)` as the other branch of a test states it, as
/// the order the other way round (issues/bv-omega-negated-word-order.md).
fn negated_word_fact(elab: &Elaborator, cx: &Cx, name: &str, ty: &Type) -> Option<WordFact> {
    let domain = crate::omega_cert::negated_domain(elab, cx, ty)?;
    let decoded = crate::inductive::decoded(&domain).into_owned();
    if let Type::El { tm, .. } = &decoded {
        for (test, relation, lemma) in [("unsigned_le", Relation::Lt, "unsigned_not_le_prop"), ("unsigned_lt", Relation::Le, "unsigned_not_lt_prop")] {
            if let Some(args) = named_args(elab, tm, &format!("bitvec::BitVec::{test}")).filter(|args| args.len() == 3) {
                if elab.key_of(&format!("bitvec_omega::{lemma}")).is_none() {
                    return None;
                }
                return Some(WordFact { args: args.into_iter().cloned().collect(), relation, swapped: true, lemma, proof: name.to_string() });
            }
        }
    }
    let Type::Id { lhs, rhs, .. } = &decoded else { return None };
    let width = word_width(elab, cx, &decoded, lhs)?;
    Some(WordFact { args: vec![width, Rc::clone(lhs), Rc::clone(rhs)], relation: Relation::Ne, swapped: false, lemma: "toNat_ne_of_ne", proof: name.to_string() })
}

/// The width of the words an equation `ty` relates, when they are words;
/// `side` is one of them.
fn word_width(elab: &Elaborator, cx: &Cx, ty: &Type, side: &Rc<Term>) -> Option<Rc<Term>> {
    let Type::Id { ty, .. } = ty else { return None };
    let ind = elab.display_tag_of(ty)?;
    if !elab.lookup_inductive("bitvec::BitVec").is_some_and(|word| word.tag == ind.tag) { return None; }
    let a = elab.spell_term_source(cx, side)?;
    // Type spellings include instantiated codes and inline lowerings. Let
    // the existing method inference recover the width in all those forms.
    let expr = parse_generated_expr(&format!("bitvec::BitVec::toNat({a})")).ok()?;
    let mark = (elab.pass.warnings.borrow().len(), elab.attempt.goal_arena.mark());
    let inferred = elab.generated_scope(|me| me.elab_infer(cx, &expr)).ok();
    let n = inferred.and_then(|(tm, _, _)| {
        let args = named_args(elab, &tm, "bitvec::BitVec::toNat")?;
        let [width, _] = args.as_slice() else { return None };
        // Spelled, so the width outlives the probe's goals.
        elab.spell_term_source(cx, width).map(|_| Rc::clone(width))
    });
    elab.pass.warnings.borrow_mut().truncate(mark.0);
    elab.attempt.goal_arena.rollback(mark.1);
    n
}

/// A guard as a goal (issues/word-guard-proof-gaps.md gap 1): `g = c` (or
/// `c = g`) for a constructor `c` of `Bool` and `g` built by `&&`, `||` and
/// `!` over tests, or an `eq_bit` test itself. Each connective is read
/// through its `bitvec_omega::guard_*` law, and each other test is a
/// smaller `bv_omega` goal (`unsigned_lt_bit(a, b) = True`, which the
/// comparison bridge proves from the values). A conjunction is `False`
/// when its right part is under its left part being `True` (a fact the
/// nested call reads), and a disjunction `True` dually: the tests carry no
/// verdict of their own to choose a side by.
fn guard_goal(elab: &Elaborator, cx: &Cx, expected: &Type) -> Option<String> {
    let Type::Id { lhs, rhs, .. } = expected else { return None };
    for (flipped, side, flag) in [(false, lhs, rhs), (true, rhs, lhs)] {
        let Some(yes) = bool_flag(elab, cx, flag) else { continue };
        if !guard_connective(elab, side) {
            continue;
        }
        let mut fresh = 0usize;
        let proof = guard_proof(elab, cx, side, yes, &mut fresh)?;
        return Some(if flipped { format!("sym({proof})") } else { proof });
    }
    None
}

/// Is `g` a guard [`guard_goal`] takes apart: a connective or an `eq_bit`.
fn guard_connective(elab: &Elaborator, g: &Rc<Term>) -> bool {
    ["bool::Bool::and", "bool::Bool::or", "bool::Bool::not", "bitvec::BitVec::eq_bit"].iter().any(|name| named_args(elab, g, name).is_some())
}

fn guard_proof(elab: &Elaborator, cx: &Cx, g: &Rc<Term>, yes: bool, fresh: &mut usize) -> Option<String> {
    let flag = |b: bool| if b { "bool::True" } else { "bool::False" };
    if let Some(args) = named_args(elab, g, "bool::Bool::and")
        && let [x, y] = args.as_slice()
    {
        let (xs, ys) = (elab.spell_term_source(cx, x)?, elab.spell_term_source(cx, y)?);
        return Some(if yes {
            let (px, py) = (guard_proof(elab, cx, x, true, fresh)?, guard_proof(elab, cx, y, true, fresh)?);
            format!("bitvec_omega::guard_and_true({xs}, {ys}, {px}, {py})")
        } else {
            let h = format!("__bv_guard{}", *fresh);
            *fresh += 1;
            let py = guard_proof(elab, cx, y, false, fresh)?;
            format!("bitvec_omega::guard_and_false({xs}, {ys}, λ ({h}: ({xs}) = bool::True) => {py})")
        });
    }
    if let Some(args) = named_args(elab, g, "bool::Bool::or")
        && let [x, y] = args.as_slice()
    {
        let (xs, ys) = (elab.spell_term_source(cx, x)?, elab.spell_term_source(cx, y)?);
        return Some(if yes {
            let h = format!("__bv_guard{}", *fresh);
            *fresh += 1;
            let py = guard_proof(elab, cx, y, true, fresh)?;
            format!("bitvec_omega::guard_or_true({xs}, {ys}, λ ({h}: ({xs}) = bool::False) => {py})")
        } else {
            let (px, py) = (guard_proof(elab, cx, x, false, fresh)?, guard_proof(elab, cx, y, false, fresh)?);
            format!("bitvec_omega::guard_or_false({xs}, {ys}, {px}, {py})")
        });
    }
    if let Some(args) = named_args(elab, g, "bool::Bool::not")
        && let [x] = args.as_slice()
    {
        let xs = elab.spell_term_source(cx, x)?;
        let px = guard_proof(elab, cx, x, !yes, fresh)?;
        return Some(format!("bitvec_omega::guard_not_{}({xs}, {px})", if yes { "true" } else { "false" }));
    }
    let gs = elab.spell_term_source(cx, g)?;
    if let Some(args) = named_args(elab, g, "bitvec::BitVec::eq_bit")
        && let [n, a, b] = args.as_slice()
    {
        let (ns, a, b) = (nat_term_source(elab, cx, n).ok()?, elab.spell_term_source(cx, a)?, elab.spell_term_source(cx, b)?);
        let (av, bv) = (format!("bitvec::BitVec::toNat({a})"), format!("bitvec::BitVec::toNat({b})"));
        let statement = if yes { format!("{av} = {bv}") } else { format!("logic::Not({av} = {bv})") };
        return Some(format!("{{ have __bv_result: ({statement}) = bv_omega; bitvec_omega::guard_eq_{}({ns}, {a}, {b}, __bv_result) }}", if yes { "true" } else { "false" }));
    }
    // Any other test: a goal of its own, which the comparison bridges prove.
    Some(format!("{{ have __bv_result: (({gs}) = {}) = bv_omega; __bv_result }}", flag(yes)))
}

/// Word equality and comparison goals use the same Nat generator through
/// an ordinary checking-position subgoal.
fn bridge_goal(elab: &Elaborator, cx: &Cx, expected: &Type) -> Option<String> {
    if let Some(source) = guard_goal(elab, cx, expected) {
        return Some(source);
    }
    // A width fit, `n.fits(64)`: the Nat order it unfolds to.
    if let Type::El { tm, .. } = expected
        && let Some(statement) = fits_statement(elab, cx, tm)
    {
        return Some(format!("{{ have __bv_result: ({statement}) = bv_omega; __bv_result }}"));
    }
    // A disequation of words, `x ≠ 0`: their values differ.
    if let Some(domain) = crate::omega_cert::negated_domain(elab, cx, expected)
        && elab.key_of("bitvec_omega::word_ne").is_some()
    {
        let decoded = crate::inductive::decoded(&domain).into_owned();
        if let Type::Id { lhs, rhs, .. } = &decoded
            && let Some(width) = word_width(elab, cx, &decoded, lhs)
        {
            let (n, a, b) = (elab.spell_term_source(cx, &width)?, elab.spell_term_source(cx, lhs)?, elab.spell_term_source(cx, rhs)?);
            let statement = format!("logic::Not(bitvec::BitVec::toNat({a}) = bitvec::BitVec::toNat({b}))");
            return Some(format!("{{ have __bv_result: ({statement}) = bv_omega; bitvec_omega::word_ne({n}, {a}, {b}, __bv_result) }}"));
        }
    }
    if let Some((args, yes, flipped)) = comparison(elab, cx, expected) {
        let spelled: Option<Vec<_>> = args.iter().map(|t| elab.spell_term_source(cx, t)).collect();
        let spelled = spelled?;
        let [n, a, b] = spelled.as_slice() else { return None };
        let av = format!("bitvec::BitVec::toNat({a})");
        let bv = format!("bitvec::BitVec::toNat({b})");
        let statement = if yes { lt(&av, &bv) } else { le(&bv, &av) };
        let proof = format!("bitvec_omega::unsigned_of_{}({n}, {a}, {b}, __bv_result)", if yes { "true" } else { "false" });
        return Some(format!("{{ have __bv_result: ({statement}) = bv_omega; {} }}", if flipped { format!("sym({proof})") } else { proof }));
    }
    // The propositions `a < b` and `a <= b` at a word, and the `<=` bit
    // equal to a constructor: the Nat order over the values, as a subgoal.
    let three = |args: Vec<&Rc<Term>>| -> Option<Vec<String>> {
        if args.len() != 3 { return None; }
        args.into_iter().map(|t| elab.spell_term_source(cx, t)).collect()
    };
    let subgoal = |statement: String, proof: String| Some(format!("{{ have __bv_result: ({statement}) = bv_omega; {proof} }}"));
    if let Type::El { tm, .. } = expected {
        for (test, strict) in [("unsigned_lt", true), ("unsigned_le", false)] {
            let Some(args) = named_args(elab, tm, &format!("bitvec::BitVec::{test}")).and_then(three) else { continue };
            let [n, a, b] = args.as_slice() else { return None };
            let (av, bv) = (format!("bitvec::BitVec::toNat({a})"), format!("bitvec::BitVec::toNat({b})"));
            let statement = if strict { lt(&av, &bv) } else { le(&av, &bv) };
            return subgoal(statement, format!("bitvec_omega::{test}_of_nat({n}, {a}, {b}, __bv_result)"));
        }
        return None;
    }
    if let Type::Id { lhs, rhs, .. } = expected {
        for (flipped, side, flag) in [(false, lhs, rhs), (true, rhs, lhs)] {
            let Some(args) = named_args(elab, side, "bitvec::BitVec::unsigned_le_bit").and_then(three) else { continue };
            let Some(yes) = bool_flag(elab, cx, flag) else { continue };
            let [n, a, b] = args.as_slice() else { return None };
            let (av, bv) = (format!("bitvec::BitVec::toNat({a})"), format!("bitvec::BitVec::toNat({b})"));
            let statement = if yes { le(&av, &bv) } else { lt(&bv, &av) };
            let proof = format!("bitvec_omega::unsigned_le_of_{}({n}, {a}, {b}, __bv_result)", if yes { "true" } else { "false" });
            return subgoal(statement, if flipped { format!("sym({proof})") } else { proof });
        }
    }
    let Type::Id { lhs, rhs, .. } = expected else { return None };
    let n = elab.spell_term_source(cx, &*word_width(elab, cx, expected, lhs)?)?;
    let a = elab.spell_term_source(cx, lhs)?;
    let b = elab.spell_term_source(cx, rhs)?;
    for (flipped, word, other) in [(false, &a, rhs), (true, &b, lhs)] {
        if let Some(args) = named_args(elab, other, "bitvec::BitVec::ofNat")
            && let [_, c] = args.as_slice()
            && let Some(c) = elab.spell_term_source(cx, c)
        {
            let proof = format!("bitvec_omega::word_eq_value({n}, {word}, {c}, __bv_result)");
            return Some(format!("{{ have __bv_result: (bitvec::BitVec::toNat({word}) = {c}) = bv_omega; {} }}", if flipped { format!("sym({proof})") } else { proof }));
        }
    }
    Some(format!("{{ have __bv_result: (bitvec::BitVec::toNat({a}) = bitvec::BitVec::toNat({b})) = bv_omega; bitvec_omega::word_eq({n}, {a}, {b}, __bv_result) }}"))
}

/// The proof `bv_omega` offers at `expected`, as source (§2). The first
/// attempt is not `careful`: it reads a goal that is a word's fact off the
/// fact, and restates every fact over a word it takes apart without trying
/// the side conditions that adds. Where the checker refuses that proof, the
/// careful one proves the goal with `omega` and leaves alone a fact whose
/// side conditions fail.
///
/// `opaque` are words kept as atoms: an attempt whose side conditions over
/// them failed is retried with them as leaves (§5.1). `wrapped` are sums and
/// differences kept whole and read through their wrap, where a fact about
/// one was left out because it may wrap (§5.2).
/// Fast zero-unfolding relevance pre-filter for `bv_omega`'s initial optimistic
/// attempt: keep facts in the 2-hop free-variable component of `expected` (or,
/// when `expected` is `False`, the innermost non-empty-var fact) plus 0-var
/// facts, skipping universally-quantified non-negation functions. If the
/// optimistic proof fails, `checking.rs` automatically retries with `careful = true`
/// over all facts in scope.
fn filter_relevant_bv_facts(elab: &Elaborator, expected: &Type, all: &[(String, Type)]) -> Vec<(String, Type)> {
    let is_non_neg_pi = |ty: &Type| match ty {
        Type::Pi { cod, .. } => {
            !matches!(&**cod, Type::El { tm, .. } if named_args(elab, tm, "logic::False").is_some())
                && !matches!(&**cod, Type::Empty { .. } | Type::SEmpty { .. })
        }
        _ => false,
    };
    let fvars: Vec<Option<HashSet<u32>>> = all
        .iter()
        .map(|(_, ty)| if is_non_neg_pi(ty) { None } else { Some(free_vars_of_type(ty)) })
        .collect();
    let mut reach = free_vars_of_type(expected);
    if reach.is_empty() {
        if let Some(last_vars) = fvars.iter().rev().flatten().find(|s| !s.is_empty()) {
            reach = last_vars.clone();
        } else {
            return all.to_vec();
        }
    }
    for _ in 0..2 {
        let mut next = reach.clone();
        for fv in fvars.iter().flatten() {
            if !fv.is_empty() && !fv.is_disjoint(&reach) {
                next.extend(fv.iter().copied());
            }
        }
        if next.len() == reach.len() {
            break;
        }
        reach = next;
    }
    all.iter()
        .zip(fvars.iter())
        .filter_map(|(fact, fv_opt)| {
            let fv = fv_opt.as_ref()?;
            fv.is_subset(&reach).then(|| fact.clone())
        })
        .collect()
}

pub(crate) fn generate(elab: &Elaborator, cx: &Cx, expected: &Type, careful: bool, opaque: &HashSet<String>, wrapped: &HashSet<String>) -> Result<Generated, String> {
    // A goal that is a defined proposition (`p.Holds()` of a step whose
    // match is on a constructor) is read as the word relation it unfolds
    // to, as `omega` reads one; the proof is checked against the original.
    let unfolded = if mentions_word(elab, expected) {
        None
    } else {
        crate::omega_cert::unfolded_proposition(elab, cx, expected, |ty| mentions_word(elab, ty))
    };
    let expected = unfolded.as_ref().unwrap_or(expected);
    let restated = aliased_goal(elab, cx, expected);
    let expected = restated.as_ref().unwrap_or(expected);
    if let Some(source) = bridge_goal(elab, cx, expected) {
        return Ok(Generated { source, prelude: String::new(), obligations: Vec::new(), retry: false, wrapping: Vec::new() });
    }
    let mut walk = Walk {
        elab,
        cx,
        atoms: Vec::new(),
        atom_index: HashMap::new(),
        nodes: Vec::new(),
        node_index: HashMap::new(),
        found: Vec::new(),
        stated: Default::default(),
        defined: HashMap::new(),
        defining: HashSet::new(),
        bridges: Vec::new(),
        splits: HashMap::new(),
        opaque: opaque.clone(),
        wrapped: wrapped.clone(),
    };
    let all_facts_in_scope = local_facts(elab, cx);
    let mut optimistic = false;
    let facts_in_scope = if !careful && all_facts_in_scope.len() > 8 {
        let filtered = filter_relevant_bv_facts(elab, expected, &all_facts_in_scope);
        if !filtered.is_empty() && filtered.len() < all_facts_in_scope.len() {
            optimistic = true;
            filtered
        } else {
            all_facts_in_scope
        }
    } else {
        all_facts_in_scope
    };
    let worded_facts = facts_in_scope.iter().any(|(_, ty)| mentions_word(elab, ty));
    for (name, ty) in &facts_in_scope {
        stated_words(elab, cx, ty, &mut walk.stated);
        if let Some((word, proof, value)) = definition(elab, cx, name, ty) {
            walk.defined.entry(word).or_insert((proof, value));
        }
    }
    walk.scan_type(expected)?;
    let mut subjects: Vec<usize> = std::mem::take(&mut walk.found);
    subjects.extend(walk.nodes.iter().enumerate().filter_map(|(i, n)| (!n.is_leaf()).then_some(i)));
    let stated = stated_bounds(&mut walk, &facts_in_scope);
    if !careful && walk.bridges.is_empty() && let Some((n, flipped, target)) = direct_goal(&mut walk, expected) {
        return Ok(generate_direct(&walk, &stated, n, flipped, &target));
    }
    width_bridges(&mut walk, expected, &facts_in_scope);
    // A fact in scope over a word the walk takes apart is restated over the
    // word's value, like the goal. Its words are optional: a word that
    // appears only there may overflow or borrow where the goal's do not.
    // Carefully, its new side conditions are tried first, and the fact is
    // left alone when one fails.
    let mut restated: Vec<(String, Type)> = Vec::new();
    // A fact refused carefully is tried again once a later one is taken:
    // its side conditions may follow from that one's comparison (`1 < n - i`
    // written before `i < n`).
    let fact_names: Vec<String> = facts_in_scope.iter().map(|(name, _)| name.clone()).collect();
    let fact_texts: Vec<String> = facts_in_scope.iter().filter_map(|(_, ty)| elab.spell_type_source(cx, ty)).collect();
    let mut pending = facts_in_scope;
    let mut wrapping: Vec<(String, Option<String>)> = Vec::new();
    loop {
        let mut refused = Vec::new();
        let mut taken = false;
        for (name, ty) in pending {
            let check = window_check(elab, cx, &name, &ty);
            let compared = if check.is_some() { None } else { word_fact(elab, cx, &name, &ty) };
            let is_comparison = compared.is_some() || check.is_some();
            if !is_comparison && !is_nat_relation(elab, cx, &ty) {
                continue;
            }
            let before = walk.clone();
            if let Some((args, fits, proof)) = check {
                let mut spelled = Vec::new();
                for operand in &args {
                    if let Some(i) = walk.word_at("64".into(), operand)? {
                        walk.found.push(i);
                        comparison_value_bridge(&mut walk, i);
                    }
                    spelled.extend(elab.spell_term_source(cx, operand));
                }
                let [base, len, limit] = spelled.as_slice() else {
                    walk = before;
                    continue;
                };
                let (bt, lt_, mt) = (format!("bitvec::BitVec::toNat({base})"), format!("bitvec::BitVec::toNat({len})"), format!("bitvec::BitVec::toNat({limit})"));
                let (statement, lemma) = if fits { (le(&add(&bt, &lt_), &mt), "window_fits_sound") } else { (lt(&mt, &add(&bt, &lt_)), "window_fits_false") };
                walk.bridges.push((format!("__bv_compare{}", walk.bridges.len()), statement,
                    format!("word_fits::{lemma}({base}, {len}, {limit}, {proof})")));
            }
            if let Some(fact) = compared {
                let [n, a, b] = fact.args.as_slice() else { continue };
                for operand in [a, b] {
                    if let Some(i) = walk.word(n, operand)? {
                        walk.found.push(i);
                        comparison_value_bridge(&mut walk, i);
                    }
                }
                let ns = nat_term_source(elab, cx, n)?;
                // A fact whose operands have no spelling here (a binder the
                // context shadows) is left out rather than failing the goal.
                let (Some(av), Some(bv)) = (elab.spell_term_source(cx, a), elab.spell_term_source(cx, b)) else {
                    walk = before;
                    continue;
                };
                let at = format!("bitvec::BitVec::toNat({av})");
                let bt = format!("bitvec::BitVec::toNat({bv})");
                let (x, y) = if fact.swapped { (&bt, &at) } else { (&at, &bt) };
                let statement = match fact.relation {
                    Relation::Lt => lt(x, y),
                    Relation::Le => le(x, y),
                    Relation::Eq => format!("{x} = {y}"),
                    Relation::Ne => format!("logic::Not({x} = {y})"),
                };
                walk.bridges.push((format!("__bv_compare{}", walk.bridges.len()), statement,
                    format!("bitvec_omega::{}({ns}, {av}, {bv}, {})", fact.lemma, fact.proof)));
            }
            if !is_comparison { walk.scan_type(&ty)?; }
            let mut found = std::mem::take(&mut walk.found);
            // A split also needs the arithmetic value of its input.
            found.extend((before.nodes.len()..walk.nodes.len()).filter(|&i| !walk.nodes[i].is_leaf()));
            if !is_comparison && walk.bridges.len() == before.bridges.len() && !found.iter().any(|&n| !walk.nodes[n].is_leaf()) {
                walk = before;
                continue;
            }
            let old: HashSet<String> = plan_for(&before, &stated, &subjects).into_iter().map(|o| o.statement).collect();
            let mut all = subjects.clone();
            all.extend(found.iter().copied());
            let new: Vec<Obligation> = plan_for(&walk, &stated, &all).into_iter().filter(|o| !old.contains(&o.statement)).collect();
            optimistic |= !careful && !new.is_empty();
            let failed = if careful { new.iter().find(|o| !holds(elab, cx, &walk, o)) } else { None };
            if let Some(o) = failed
                && let Some(&n) = walk.node_index.get(&o.word)
                && let Kind::Add(..) | Kind::Sub(..) = walk.nodes[n].kind
                && walk.nodes[n].width.parse::<u32>().is_ok()
                && !wrapping.iter().any(|(w, _)| w == &o.word)
            {
                let sum = matches!(walk.nodes[n].kind, Kind::Add(..)).then(|| walk.nodes[n].width.clone());
                wrapping.push((o.word.clone(), sum));
            }
            if failed.is_none() {
                subjects.extend(found);
                taken = true;
                if !is_comparison { restated.push((name, ty)); }
            } else {
                walk = before;
                refused.push((name, ty));
            }
        }
        if !taken || refused.is_empty() {
            break;
        }
        pending = refused;
    }
    if walk.nodes.is_empty() {
        // Words only as `toNat` atoms of Nat facts (`¬(a.toNat() =
        // b.toNat())` beside `h: a.toNat() < b.toNat()`, an `eq_bit = False`
        // leaf's subgoal): nothing is bridged, and `omega` reads the atoms
        // as they stand.
        if worded_facts || mentions_word(elab, expected) {
            return Ok(Generated { source: "omega".into(), prelude: String::new(), obligations: Vec::new(), retry: false, wrapping: Vec::new() });
        }
        return Err("found no `toNat` of a word in the goal or unsigned comparison in scope; use `omega`".into());
    }
    // A leaf a fact defines is still a leaf here: its `toNat` stays an atom
    // for `omega`, beside the fact that defines it, rather than a variable
    // restating that fact.
    subjects.retain(|&n| !walk.nodes[n].is_leaf());
    subjects.sort_unstable();
    subjects.dedup();

    let hidden_roots = hidden_roots(&fact_names, &restated);

    let prelude = prelude(&walk);
    let restated: Vec<(String, String)> = restated.iter()
        .map(|(name, ty)| elab.spell_type_source(cx, ty).map(|spelled| (name.clone(), spelled)).ok_or("could not spell a fact in scope"))
        .collect::<Result<_, _>>()?;
    let mut e = Emitter::new(&walk, &stated);
    // A word a fact in scope mentions (`1 < n - i`, or a restated Nat fact)
    // is a *hypothesis word*: that fact says something about its `toNat`,
    // which a side condition can use only beside the word's own fact. So
    // the side conditions are proved in stages (§2): the `k`th hypothesis
    // word's, given the facts of the words before it, and then the rest,
    // given every hypothesis word's fact. A stage with facts is proved over
    // Nat variables like the goal, before any fact exists.
    // A word built from a literal says nothing a side condition lacks: its
    // value is the literal, given by its comparison bridge or its own fact.
    let mentioned = |n: usize| {
        if let Kind::Value(_, _, NatSyn::Lit(_)) = walk.nodes[n].kind {
            return false;
        }
        let value = format!("bitvec::BitVec::toNat({})", walk.nodes[n].word);
        walk.bridges.iter().any(|(_, statement, _)| statement.contains(&value)) || restated.iter().any(|(_, spelled)| spelled.contains(&value))
    };
    let hypothesis_words: Vec<usize> = subjects.iter().copied().filter(|&n| mentioned(n)).collect();
    let mut stages: Vec<(Vec<usize>, std::ops::Range<usize>)> = Vec::new();
    let mut seen = HashSet::new();
    for (k, &h) in hypothesis_words.iter().enumerate() {
        let from = e.obligations.len();
        e.plan(h, &mut seen);
        stages.push((hypothesis_words[..k].to_vec(), from..e.obligations.len()));
    }
    let from = e.obligations.len();
    for &n in &subjects {
        e.plan(n, &mut seen);
    }
    stages.push((hypothesis_words.clone(), from..e.obligations.len()));
    stages.retain(|(_, range)| !range.is_empty());
    e.choose_atoms(&|n| {
        let value = format!("bitvec::BitVec::toNat({})", walk.nodes[n].word);
        walk.bridges.iter().any(|(_, statement, _)| statement.contains(&value)) || fact_texts.iter().any(|text| text.contains(&value))
    });

    // `toNat(w)` of each of `nodes` as a Nat variable `__bv_wN`, the longest
    // spelling first so an inner word is not replaced inside an outer one.
    let generalise = |nodes: &[usize], text: String| {
        let mut by_length = nodes.to_vec();
        by_length.sort_by_key(|&n| std::cmp::Reverse(walk.nodes[n].word.len()));
        by_length.iter().fold(text, |text, &n| {
            text.replace(&format!("bitvec::BitVec::toNat({})", walk.nodes[n].word), &format!("__bv_w{n}"))
        })
    };
    // The binders that take `nodes`' values and facts, then every bridge and
    // restated fact over them, and the names they bind. Rebinding a fact
    // under its own name hides the original from the `omega` inside.
    let binders = |e: &Emitter, nodes: &[usize]| {
        let mut binders = String::new();
        let mut names = Vec::new();
        for &n in nodes {
            binders.push_str(&format!("(__bv_w{n}: Nat) → "));
            names.push(format!("__bv_w{n}"));
        }
        for &n in nodes {
            let (p, q) = &e.forms[n];
            binders.push_str(&format!("(__bv_h{n}: {} = {}) → ", add(&format!("__bv_w{n}"), &e.spell(q)), e.spell(p)));
            names.push(format!("__bv_h{n}"));
        }
        for (name, statement, _) in &walk.bridges {
            binders.push_str(&format!("({name}: {}) → ", generalise(nodes, statement.clone())));
            names.push(name.clone());
        }
        // A conjunct's name is a projection path (`m.left`), which is no
        // binder: it is bound fresh, and its root is hidden as `True` once
        // every conjunct read from it is restated.
        for (k, (name, spelled)) in restated.iter().enumerate() {
            let binder = restated_binder(k, name);
            binders.push_str(&format!("({binder}: {}) → ", generalise(nodes, spelled.clone())));
            names.push(binder);
        }
        for root in &hidden_roots {
            binders.push_str(&format!("({root}: True) → "));
            names.push(root.clone());
        }
        (binders, names)
    };

    let mut source = format!("{{\n{prelude}\n");
    // The goal over Nat variables for the words taken apart, proved before
    // any fact exists: `omega` must never meet a composite word's `toNat`,
    // where its atom fallback would reduce into the bits.
    if !subjects.is_empty() {
        let goal = generalise(&subjects, elab.spell_type_source(cx, expected).ok_or("could not spell the goal")?);
        let (binders, names) = binders(&e, &subjects);
        source.push_str(&format!("have __bv_goal: ({binders}{goal}) = λ {} => omega;\n", names.join(" ")));
    }
    // Each stage's side conditions as a balanced conjunction; one with facts
    // is an implication from them, applied once they exist.
    let mut paths = vec![String::new(); e.obligations.len()];
    let mut applications: Vec<(usize, String)> = Vec::new();
    let mut bundles = Vec::new();
    for (k, (given, range)) in stages.iter().enumerate() {
        let bundle = if k == 0 { "__bv_obligations".to_string() } else { format!("__bv_obligations{k}") };
        let parts: Vec<&Obligation> = e.obligations[range.clone()].iter().collect();
        let (statement, proof) = balanced(&parts, range.start, &mut paths, String::new());
        for path in &mut paths[range.clone()] {
            *path = format!("{bundle}{path}");
        }
        if given.is_empty() {
            source.push_str(&format!("have {bundle}: ({statement}) = {proof};\n"));
        } else {
            let (binders, names) = binders(&e, given);
            let lambda = format!("λ {} => ", names.join(" "));
            for o in &mut e.obligations[range.clone()] {
                o.probe = Some((format!("{binders}{}", generalise(given, o.statement.clone())), lambda.clone()));
            }
            source.push_str(&format!("have __bv_stage{k}: ({binders}{}) = {lambda}{proof};\n", generalise(given, statement.clone())));
            applications.push((k, statement));
        }
        bundles.push(bundle);
    }
    e.paths = paths;
    for (k, statement) in applications {
        let given = &stages[k].0;
        let mut arguments = Vec::new();
        for &n in given {
            arguments.push(format!("bitvec::BitVec::toNat({})", walk.nodes[n].word));
        }
        for &n in given {
            arguments.push(e.fact(n));
        }
        arguments.extend(walk.bridges.iter().map(|(name, _, _)| name.clone()));
        arguments.extend(restated.iter().map(|(name, _)| name.clone()));
        arguments.extend(hidden_roots.iter().map(|_| "trivial".to_string()));
        let line = format!("have {}: ({statement}) = __bv_stage{k}({});", bundles[k], arguments.join(", "));
        e.lines.push(line);
    }
    let mut arguments = Vec::new();
    for &n in &subjects {
        arguments.push(format!("bitvec::BitVec::toNat({})", walk.nodes[n].word));
    }
    for &n in &subjects {
        let fact = e.fact(n);
        arguments.push(fact);
    }
    for (name, _, _) in &walk.bridges {
        arguments.push(name.clone());
    }
    for (name, _) in &restated {
        arguments.push(name.clone());
    }
    for _ in &hidden_roots {
        arguments.push("trivial".into());
    }
    for line in &e.lines {
        source.push_str(line);
        source.push('\n');
    }
    // The last step must not see the bundles: `omega` would split them.
    for bundle in &bundles {
        source.push_str(&format!("have {bundle} = trivial;\n"));
    }
    if subjects.is_empty() {
        source.push_str("omega\n}");
    } else {
        source.push_str(&format!("__bv_goal({})\n}}", arguments.join(", ")));
    }
    Ok(Generated { source, prelude, obligations: e.obligations, retry: optimistic, wrapping })
}

/// The unsigned moduli and maxima (`bitvec_bounds`), each with its value.
pub(crate) const WIDTH_CONSTANTS: [(&str, &str); 8] = [
    ("bitvec_bounds::U8_MOD", "256"),
    ("bitvec_bounds::U16_MOD", "65536"),
    ("bitvec_bounds::U32_MOD", "4294967296"),
    ("bitvec_bounds::U64_MOD", "18446744073709551616"),
    ("bitvec_bounds::U8_MAX", "255"),
    ("bitvec_bounds::U16_MAX", "65535"),
    ("bitvec_bounds::U32_MAX", "4294967295"),
    ("bitvec_bounds::U64_MAX", "18446744073709551615"),
];

/// A width fit `n.fits(w)` (or `x.fits(w)` of a word) as the Nat order it
/// unfolds to, `n < 2^w`, with its proof.
fn fits_statement(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>) -> Option<String> {
    if let Some(args) = named_args(elab, tm, "bitvec_bounds::Nat::fits")
        && let [n, w] = args.as_slice()
    {
        let (n, w) = (nat_term_source(elab, cx, n).ok()?, nat_term_source(elab, cx, w).ok()?);
        return Some(lt(&n, &format!("nat::Nat::pow(2, {w})")));
    }
    if let Some(args) = named_args(elab, tm, "bitvec_bounds::BitVec::fits")
        && let [_, x, w] = args.as_slice()
    {
        let (x, w) = (elab.spell_term_source(cx, x)?, nat_term_source(elab, cx, w).ok()?);
        return Some(lt(&format!("bitvec::BitVec::toNat({x})"), &format!("nat::Nat::pow(2, {w})")));
    }
    None
}

/// What `omega` would otherwise read as atoms (issues/u64-nat-bridge.md):
/// a fact `n.fits(64)`, restated as `n < 2^64`, and a modulus or maximum
/// constant (`U64_MOD`) the goal or a fact mentions, equated to its value,
/// so a bound written against `U64_MOD` bounds a word's sum or shift.
fn width_bridges(walk: &mut Walk, expected: &Type, facts: &[(String, Type)]) {
    let (elab, cx) = (walk.elab, walk.cx);
    for (name, ty) in facts {
        let Type::El { tm, .. } = ty else { continue };
        let Some(statement) = fits_statement(elab, cx, tm) else { continue };
        if !walk.bridges.iter().any(|(_, other, _)| other == &statement) {
            walk.bridges.push((format!("__bv_fits{}", walk.bridges.len()), statement, name.clone()));
        }
    }
    let mut texts: Vec<String> = facts.iter().filter_map(|(_, ty)| elab.spell_type_source(cx, ty)).collect();
    texts.extend(elab.spell_type_source(cx, expected));
    for (constant, value) in WIDTH_CONSTANTS {
        if elab.key_of(constant).is_none() || !texts.iter().any(|text| text.contains(constant)) {
            continue;
        }
        let statement = format!("{constant} = {value}");
        if !walk.bridges.iter().any(|(_, other, _)| other == &statement) {
            walk.bridges.push((format!("__bv_width{}", walk.bridges.len()), statement, "refl".into()));
        }
    }
}

/// Every side condition as one leaf of a *balanced* conjunction, proved in
/// the entry context, where no fact is in scope (§2); sets each one's path.
fn bundle(e: &mut Emitter, source: &mut String) -> usize {
    let count = e.obligations.len();
    let mut paths = vec![String::new(); count];
    if count > 0 {
        let parts: Vec<&Obligation> = e.obligations.iter().collect();
        let (statement, proof) = balanced(&parts, 0, &mut paths, String::new());
        source.push_str(&format!("have __bv_obligations: ({statement}) = {proof};\n"));
    }
    e.paths = paths.iter().map(|p| format!("__bv_obligations{p}")).collect();
    count
}

/// The goal is node `n`'s fact: its side conditions, its fact, and the
/// lemma that reads the goal off it.
fn generate_direct(walk: &Walk, stated: &[StatedBound], n: usize, flipped: bool, target: &Target) -> Generated {
    let prelude = prelude(walk);
    let mut e = Emitter::new(walk, stated);
    let mut seen = HashSet::new();
    e.plan(n, &mut seen);
    match target {
        Target::Whole(syn, _) => e.plan_syn(syn, &mut seen),
        Target::Diff(sa, _, sb, _) => {
            e.plan_syn(sa, &mut seen);
            e.plan_syn(sb, &mut seen);
        }
    }
    let mut source = format!("{{\n{prelude}\n");
    let count = bundle(&mut e, &mut source);
    let fact = e.fact(n);
    let (p, q) = e.forms[n].clone();
    let value = format!("bitvec::BitVec::toNat({})", walk.nodes[n].word);
    let proof = match target {
        Target::Whole(syn, r) => {
            let hr = e.reify(syn, r);
            format!("bitvec_omega::fact_value({value}, {}, {r}, {fact}, {hr})", e.spell(&p))
        }
        Target::Diff(sa, a, sb, b) => {
            let (ha, hb) = (e.reify(sa, a), e.reify(sb, b));
            format!("bitvec_omega::fact_diff({value}, {}, {}, {a}, {b}, {fact}, {ha}, {hb})", e.spell(&q), e.spell(&p))
        }
    };
    for line in &e.lines {
        source.push_str(line);
        source.push('\n');
    }
    if count > 0 {
        source.push_str("have __bv_obligations = trivial;\n");
    }
    source.push_str(&if flipped { format!("sym({proof})\n}}") } else { format!("{proof}\n}}") });
    Generated { source, prelude, obligations: e.obligations, retry: true, wrapping: Vec::new() }
}

/// A fact that gives a word's value: `toNat(w) = v` or `v = toNat(w)`, with
/// the word spelled, the fact's proof as `toNat(w) = v`, and `v`.
fn definition(elab: &Elaborator, cx: &Cx, name: &str, ty: &Type) -> Option<(String, String, Rc<Term>)> {
    let Type::Id { ty, lhs, rhs, .. } = ty else { return None };
    if elab.display_type(cx, ty) != "Nat" {
        return None;
    }
    for (flipped, side, other) in [(false, lhs, rhs), (true, rhs, lhs)] {
        if let Some(args) = named_args(elab, side, "bitvec::BitVec::toNat")
            && let [_, word] = args.as_slice()
            && let Some(spelled) = elab.spell_term_source(cx, word)
        {
            let proof = if flipped { format!("sym({name})") } else { name.to_string() };
            return Some((spelled, proof, Rc::clone(other)));
        }
    }
    None
}

/// The bindings before any side condition: each leaf's range, for `omega`
/// to read.
fn prelude(walk: &Walk) -> String {
    let mut out = Vec::new();
    for (i, node) in walk.nodes.iter().enumerate() {
        if let Kind::Leaf | Kind::Defined(..) = node.kind {
            let statement = lt(&format!("bitvec::BitVec::toNat({})", node.word), &format!("nat::Nat::pow(2, {})", node.width));
            out.push(format!("have __bv_range_{i}: ({statement}) = bitvec::BitVec::toNat_lt_pow({}, {});", node.width, node.word));
        }
    }
    for (name, statement, proof) in &walk.bridges {
        out.push(format!("have {name}: ({statement}) = {proof};"));
    }
    out.join("\n")
}

/// What a refusal over a sum of words that may wrap says (§5.2): the
/// reader's first guess is that the tactic is weak, and the claim is
/// usually false there.
pub(crate) fn sum_wraps(width: &str) -> String {
    format!("a sum of words wraps past 2^{width}, so a test of `a + b` does not bound `a` and `b` \
        (at `a = 2^{width} - 1`, `b = 2`, `a + b` is 1); test without the sum, \
        `b <= limit ∧ a <= limit - b` or `word_fits::window_fits(a, b, limit)`, \
        or rule the carry out beside it, `a <= a + b`")
}

/// A comparison against a Nat-built word must expose that word's value
/// before the arithmetic side conditions: otherwise a subtraction's
/// no-borrow sees `toNat(ofNat(c)) <= s`, while its form needs `c <= s`.
/// Only an independently checked bound permits this early fact. A wrapping
/// comparison operand remains opaque, as comparisons alone never bound the
/// Nat it was built from.
fn comparison_value_bridge(walk: &mut Walk, i: usize) {
    let node = &walk.nodes[i];
    let Kind::Value(lemma, c, syn) = &node.kind else { return };
    let statement = format!("bitvec::BitVec::toNat({}) = {c}", node.word);
    if walk.bridges.iter().any(|(_, other, _)| other == &statement) { return; }
    let lemma = if *lemma == "ofNat_row" {
        "bitvec::BitVec::toNat_ofNat"
    } else {
        "bitvec_nat::toNat_word_of_nat"
    };
    let bound = if matches!(syn, NatSyn::Lit(_)) { "trivial" } else { "omega" };
    let proof = format!("{lemma}({}, {c}, {bound})", node.width);
    let source = format!("{{ have __bv_value: ({statement}) = {proof}; __bv_value }}");
    let Ok(expr) = parse_generated_expr(&source) else { return };
    let elab = walk.elab;
    let mark = (elab.pass.warnings.borrow().len(), elab.attempt.goal_arena.mark());
    let checked = elab.generated_scope(|me| me.elab_infer(walk.cx, &expr)).is_ok();
    elab.pass.warnings.borrow_mut().truncate(mark.0);
    elab.attempt.goal_arena.rollback(mark.1);
    if checked {
        walk.bridges.push((format!("__bv_compare_value{}", walk.bridges.len()), statement, proof));
    }
}

/// Whether `omega` proves `o` in the entry context, for an optional word.
fn holds(elab: &Elaborator, cx: &Cx, walk: &Walk, o: &Obligation) -> bool {
    let source = format!("{{\n{}\nhave __bv_side: ({}) = omega;\n__bv_side\n}}", prelude(walk), o.statement);
    let Ok(expr) = parse_generated_expr(&source) else { return false };
    // A probe: its named atom lists are not the proof's.
    let mark = (elab.pass.warnings.borrow().len(), elab.attempt.goal_arena.mark());
    let holds = elab.generated_scope(|me| me.elab_infer(cx, &expr)).is_ok();
    elab.pass.warnings.borrow_mut().truncate(mark.0);
    elab.attempt.goal_arena.rollback(mark.1);
    holds
}

/// The conjunction of `parts` as a balanced tree, with its proof (`omega` at
/// every leaf, `trivial` at a closed one); records each leaf's projection
/// path from the root.
fn balanced(parts: &[&Obligation], first: usize, paths: &mut [String], path: String) -> (String, String) {
    if let [one] = parts {
        paths[first] = path;
        return (one.statement.clone(), if one.closed { "trivial" } else { "omega" }.into());
    }
    let half = parts.len() / 2;
    let (ls, lp) = balanced(&parts[..half], first, paths, format!("{path}.left"));
    let (rs, rp) = balanced(&parts[half..], first + half, paths, format!("{path}.right"));
    (format!("({ls}) ∧ ({rs})"), format!("⟨{lp}, {rp}⟩"))
}

/// The words under a `toNat` in `ty`, spelled.
fn stated_words(elab: &Elaborator, cx: &Cx, ty: &Type, out: &mut HashSet<String>) {
    fn go(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>, out: &mut HashSet<String>) {
        if let Some(args) = named_args(elab, tm, "bitvec::BitVec::toNat")
            && let [_, word] = args.as_slice()
        {
            if let Some(spelled) = elab.spell_term_source(cx, word) {
                out.insert(spelled);
            }
            return;
        }
        if let Term::Succ(inner) = &**tm {
            return go(elab, cx, inner, out);
        }
        for arg in crate::spelling::app_spine(tm).1 {
            go(elab, cx, arg, out);
        }
    }
    match ty {
        Type::El { tm, .. } => go(elab, cx, tm, out),
        Type::Id { lhs, rhs, .. } => {
            go(elab, cx, lhs, out);
            go(elab, cx, rhs, out);
        }
        _ => {}
    }
}

/// Whether `ty` compares words or mentions the `toNat` of one: where a stuck `omega` has
/// `bv_omega` to fall back on.
pub(crate) fn mentions_word(elab: &Elaborator, ty: &Type) -> bool {
    fn go(elab: &Elaborator, tm: &Rc<Term>) -> bool {
        if named_args(elab, tm, "bitvec::BitVec::toNat").is_some() {
            return true;
        }
        if let Term::Succ(inner) = &**tm {
            return go(elab, inner);
        }
        crate::spelling::app_spine(tm).1.into_iter().any(|arg| go(elab, arg))
    }
    // A word's own order, `a < b` or `a <= b` at a word, and a word's test
    // bit stated equal to a constructor.
    let compares = |tm: &Rc<Term>| {
        ["bitvec::BitVec::unsigned_lt", "bitvec::BitVec::unsigned_le", "bitvec::BitVec::unsigned_lt_bit", "bitvec::BitVec::unsigned_le_bit", "bitvec::BitVec::eq_bit"]
            .iter()
            .any(|name| named_args(elab, tm, name).is_some())
    };
    match ty {
        Type::El { tm, .. } => compares(tm) || go(elab, tm),
        Type::Id { lhs, rhs, .. } => compares(lhs) || compares(rhs) || go(elab, lhs) || go(elab, rhs),
        _ => false,
    }
}

/// Whether `omega` reads `ty` as a fact: a Nat order or equation.
pub(crate) fn is_nat_relation(elab: &Elaborator, cx: &Cx, ty: &Type) -> bool {
    match ty {
        Type::El { tm, .. } => ["nat::Nat::Le", "nat::Nat::Lt"].iter().any(|name| named_args(elab, tm, name).is_some()),
        Type::Id { ty, .. } => elab.display_type(cx, ty) == "Nat",
        _ => false,
    }
}

/// The binder for the `k`th restated fact: its own name when that is an
/// identifier, a fresh one for a conjunct's projection path (`m.left`).
fn restated_binder(k: usize, name: &str) -> String {
    if name.contains('.') { format!("__bv_fact{k}") } else { name.to_string() }
}

/// The roots of the restated conjuncts (`m` of `m.left`) every one of whose
/// conjuncts is restated: hiding them keeps the original composite words
/// from the `omega` inside, as rebinding does for a plain name.
fn hidden_roots(fact_names: &[String], restated: &[(String, Type)]) -> Vec<String> {
    let mut roots: Vec<String> = Vec::new();
    for (name, _) in restated {
        let Some((root, _)) = name.split_once('.') else { continue };
        if roots.iter().any(|r| r == root) {
            continue;
        }
        let prefix = format!("{root}.");
        let all = fact_names
            .iter()
            .filter(|f| f.starts_with(&prefix))
            .all(|f| restated.iter().any(|(r, _)| r == f));
        if all {
            roots.push(root.to_string());
        }
    }
    roots
}

/// The goal with each term that does not spell read as a reduct that does:
/// a call whose definition steps to a local (`s.put(i, v, inside := …).len()`
/// of a `Bytes(n)` is `n`), or a field of a value built in place (`b.next.lo`
/// where `b` is a constructor's payload, after `Pass::Keeps` steps: it is
/// the `lo` the value was built with). The found proof inside such a call,
/// or the encoding of the payload, has no source spelling, which would leave
/// the whole goal unspellable; the restated goal is the same type up to
/// conversion, which is how the proof written for it is checked against the
/// original.
pub(crate) fn aliased_goal(elab: &Elaborator, cx: &Cx, expected: &Type) -> Option<Type> {
    // Whether `tm` spells once `out` holds its replacements. Arguments are
    // read first, so a comparison is never unfolded for an operand's sake:
    // a call whose every argument spells (or is replaced) spells. Only where
    // that fails is the term itself followed to a reduct that spells.
    fn collect(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>, out: &mut Vec<(Term, Term)>) -> bool {
        if elab.spell_term_source(cx, tm).is_some() {
            return true;
        }
        if let Term::Succ(inner) = &**tm {
            return collect(elab, cx, inner, out);
        }
        let (head, args) = crate::spelling::app_spine(tm);
        let call = matches!(head, Term::GlobalTm { .. }) && !args.is_empty();
        let oracle = elab.goal_oracle();
        // A call that steps to a local is that local, whatever its
        // arguments: the found proof inside it is never read.
        if call && let Some(local) = oracle.unfold_to(&cx.gamma, tm, Unfold::WordShape, |reduct| matches!(reduct, Term::Var(_)).then_some(reduct)) {
            out.push(((**tm).clone(), local));
            return true;
        }
        let mark = out.len();
        let mut all = true;
        for arg in &args {
            all &= collect(elab, cx, arg, out);
        }
        if call && all && out.len() > mark {
            return true;
        }
        // A reduct headed by a call or a local, which the walk takes apart
        // by its head, over one headed by a destructor (`Range(…).lo` spells
        // as the field, but its head is a projection).
        let mut first = None;
        let reduct = oracle.unfold_to(&cx.gamma, tm, Unfold::WordShape, |reduct| {
            if elab.spell_term_source(cx, &reduct).is_none() {
                return None;
            }
            if matches!(crate::spelling::app_spine(&reduct).0, Term::GlobalTm { .. } | Term::Var(_) | Term::NatLit(_) | Term::Zero) {
                return Some(reduct);
            }
            first.get_or_insert(reduct);
            None
        }).or(first);
        match reduct {
            Some(reduct) => {
                out.truncate(mark);
                out.push(((**tm).clone(), reduct));
                true
            }
            None => false,
        }
    }
    let mut pairs = Vec::new();
    match expected {
        Type::El { tm, .. } => {
            collect(elab, cx, tm, &mut pairs);
        }
        Type::Id { lhs, rhs, .. } => {
            collect(elab, cx, lhs, &mut pairs);
            collect(elab, cx, rhs, &mut pairs);
        }
        _ => {}
    }
    if pairs.is_empty() {
        return None;
    }
    // Abstracted under a binder `z` the replacements never mention, then
    // `z` instantiated away.
    let pairs: Vec<(Term, Term)> = pairs.into_iter().map(|(pat, local)| (pat, local.shift_local(1))).collect();
    Some(expected.abstract_local_with_all(&pairs)?.inst_top(0, &Term::TmNat))
}
