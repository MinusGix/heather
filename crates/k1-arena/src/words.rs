//! Machine words. A word whose bits are all known is held as a width and a
//! number while evaluating, and operations on such words run directly.
//!
//! Nothing here is about one library. A word type is any data type built like
//! `BitVec`: a chain of two-valued bits, lowest first, indexed by its length.
//! An operation is a definition that satisfies the equations in `justify_word`
//! on unknown words, as in `fast.rs`. Most of them say "do this to the first
//! bit, and the same to the rest". The kernel reads what is done to a bit off
//! the definition, has the equations confirm it, and then loops over the bits.
//! So there is no separate code for adding, subtracting, or any logic gate.
use super::*;
use value::{Frame, Num, State, T, V, Val, ZERO};

/// A chain of bits. All are IDs: the family, its two constructors, and the
/// two constructors of its bits, which stand for 0 and 1 in that order.
#[derive(Clone, Copy, Debug)]
pub(in crate::arena) struct WordType {
    pub(super) nil: u32,
    pub(super) cons: u32,
    pub(super) bit: u32,
    /// The conversion from numbers, for writing words down.
    pub(in crate::arena) of_nat: Option<u32>,
}
impl WordType {
    fn value(&self, bit: bool) -> Val { Val::Const(self.bit + 1 + u32::from(bit), 0) }
    fn read(&self, v: Val) -> Option<bool> { [false, true].into_iter().find(|&b| self.value(b) == v) }
}
/// Tables have one bit for each case, counting the first input as the lowest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::arena) enum WordOp {
    /// `f n x` is the low `n` bits of a number.
    OfNat,
    /// `f n w` is the number a word stands for.
    ToNat,
    /// `f n w i` is bit `i`, or 0 past the end.
    Get,
    /// `f n g w v` applies `g` to each pair of bits.
    Zip,
    /// `f n w` changes each bit by a table.
    Map(u8),
    /// `f n w v c` runs over pairs of bits with a carry `c`. The tables give
    /// each bit and the next carry.
    Scan { out: u8, next: u8 },
    /// `f n w` moves each bit up one place, and puts this one at the bottom.
    Up(bool),
    /// `f n w` moves each bit down one place. The top one becomes what the
    /// table gives for it.
    Down(u8),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct Word {
    pub(super) family: u32,
    pub(super) width: u32,
    pub(super) bits: Num,
}
/// What an operation needs to know about an argument.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Want { Number, Word, Bit }
/// Longer words stay as they are written. Opening one bit by bit copies it
/// each time.
pub(super) const MAX_WIDTH: u32 = 1 << 14;

impl WordOp {
    pub fn arity(self) -> usize {
        match self {
            WordOp::Zip | WordOp::Scan { .. } => 4,
            WordOp::Get => 3,
            _ => 2,
        }
    }
    /// The arguments to work out, in order. The width comes with the word.
    pub(super) fn wants(self) -> &'static [(usize, Want)] {
        match self {
            WordOp::OfNat => &[(0, Want::Number), (1, Want::Number)],
            WordOp::Get => &[(1, Want::Word), (2, Want::Number)],
            WordOp::Zip => &[(2, Want::Word), (3, Want::Word)],
            WordOp::Scan { .. } => &[(1, Want::Word), (2, Want::Word), (3, Want::Bit)],
            _ => &[(1, Want::Word)],
        }
    }
}
fn entry(table: u8, case: usize) -> bool { table >> case & 1 == 1 }
fn bit(n: &[u64], i: u32) -> bool { n.get(i as usize / 64).is_some_and(|w| w >> (i % 64) & 1 == 1) }
/// Where the bits of `a` and `b` below `width` make up this case.
fn matching(a: &[u64], b: &[u64], width: u32, case: usize) -> impl Iterator<Item = u64> {
    let side = move |n: &[u64], i: usize, on: usize| n.get(i).copied().unwrap_or(0) ^ if on == 0 { !0 } else { 0 };
    (0..width.div_ceil(64)).map(move |i| {
        let inside = !0 >> (64 - (width - 64 * i).min(64));
        side(a, i as usize, case & 1) & side(b, i as usize, case & 2) & inside
    })
}
/// The number with these bits, lowest first.
fn collect(bits: impl Iterator<Item = bool>) -> Vec<u64> {
    let mut out = vec![];
    for (i, b) in bits.enumerate() {
        if i % 64 == 0 { out.push(0); }
        if b { *out.last_mut().unwrap() |= 1 << (i % 64); }
    }
    while out.last() == Some(&0) { out.pop(); }
    out
}

impl Arena {
    /// The type of a constant without universe parameters.
    fn plain_type(&self, id: u32) -> Option<Node> {
        let entry = self.prefix.get(id as usize)?;
        (entry.params == 0).then(|| self.node(entry.ty))
    }
    /// One layer of a term, if it has this shape.
    fn layer(&self, n: Node, tag: Tag) -> Option<[Node; 2]> {
        (n.tag == tag).then(|| [self.node(E(n.operands[0])), self.node(E(n.operands[1]))])
    }
    fn is_plain(&self, n: Node, id: u32) -> bool {
        n.tag == Const && n.operands[0] == id && self.arguments(n).is_empty()
    }
    /// Whether this is `family` applied to the variable `i`.
    fn is_word(&self, n: Node, family: u32, i: u32) -> bool {
        self.layer(n, App).is_some_and(|[f, x]| self.is_plain(f, family) && x.tag == Var && x.operands[0] == i)
    }
    /// Whether `family` has exactly two constructors, which come right after
    /// it, and is alone in its block.
    fn two_way(&self, family: u32) -> bool {
        matches!(self.kinds.get(&family), Some(Kind::Ind))
            && (1..3).all(|i| matches!(self.kinds.get(&(family + i)), Some(Kind::Ctor { rec, .. }) if *rec == family + 3))
    }
    /// Recognize `nil: W 0` and `cons: (n: Nat) → B → W n → W (Succ n)`.
    pub(super) fn word_type(&self, family: u32) -> Option<WordType> {
        if let Some(&w) = self.words.get(&family) { return Some(w); }
        if !self.two_way(family) { return None; }
        let [f, zero] = self.layer(self.plain_type(family + 1)?, App)?;
        let is_zero = zero.tag == Zero || zero.tag == NatLit && zero.operands[..2] == [0, 0];
        if !self.is_plain(f, family) || !is_zero { return None; }
        let [nat, rest] = self.layer(self.plain_type(family + 2)?, Pi)?;
        let [bit, rest] = self.layer(rest, Pi)?;
        let [tail, made] = self.layer(rest, Pi)?;
        let [f, next] = self.layer(made, App)?;
        let n = self.parts_of(next, Succ)?;
        if nat.tag != Nat || !self.is_word(tail, family, 1) || !self.is_plain(f, family)
            || n.tag != Var || n.operands[0] != 2 { return None; }
        let b = bit.operands[0];
        let bare = |id| self.plain_type(id).is_some_and(|t| self.is_plain(t, b));
        if !self.is_plain(bit, b) || !self.two_way(b) || !bare(b + 1) || !bare(b + 2) { return None; }
        Some(WordType { nil: family + 1, cons: family + 2, bit: b, of_nat: None })
    }
    fn parts_of(&self, n: Node, tag: Tag) -> Option<Node> {
        (n.tag == tag).then(|| self.node(E(n.operands[0])))
    }
    /// The word operations a definition could be, going by its type.
    pub(super) fn word_candidates(&self, id: u32) -> Option<(u32, Vec<WordOp>)> {
        let mut ty = self.plain_type(id)?;
        self.prefix[id as usize].body?;
        let mut doms = vec![];
        while let Some([dom, rest]) = self.layer(ty, Pi) {
            if doms.len() == 4 { return None; }
            doms.push(dom);
            ty = rest;
        }
        if doms.len() < 2 || doms[0].tag != Nat { return None; }
        // The family is in the result, or in the first argument after `n`.
        let family = [ty, doms[1]].into_iter().find_map(|n| {
            let [f, _] = self.layer(n, App)?;
            (f.tag == Const).then_some(f.operands[0])
        })?;
        let w = self.word_type(family)?;
        let bits = |n: Node| self.is_plain(n, w.bit);
        let word = |i: usize| self.is_word(doms[i], family, i as u32 - 1);
        let gives = self.is_word(ty, family, doms.len() as u32 - 1);
        let gate = |n: Node| self.layer(n, Pi).is_some_and(|[a, rest]| {
            bits(a) && self.layer(rest, Pi).is_some_and(|[b, c]| bits(b) && bits(c))
        });
        let ops = match doms.len() {
            2 if gives && doms[1].tag == Nat => vec![WordOp::OfNat],
            2 if word(1) && ty.tag == Nat => vec![WordOp::ToNat],
            // The tables are filled in while checking.
            2 if word(1) && gives => vec![WordOp::Map(0), WordOp::Up(false), WordOp::Down(0)],
            3 if word(1) && doms[2].tag == Nat && bits(ty) => vec![WordOp::Get],
            4 if gives && word(2) && word(3) && gate(doms[1]) => vec![WordOp::Zip],
            4 if gives && word(1) && word(2) && bits(doms[3]) => vec![WordOp::Scan { out: 0, next: 0 }],
            _ => return None,
        };
        Some((family, ops))
    }
    pub(super) fn register_word_op(&mut self, id: u32, family: u32, op: WordOp) {
        let Some(mut w) = self.word_type(family) else { return };
        if op == WordOp::OfNat { w.of_nat = Some(w.of_nat.map_or(id, |first| first.min(id))); }
        self.words.insert(family, w);
        self.fast.insert(id, Op::Word(family, op));
    }
    pub(super) fn recognize_word(&mut self, id: u32, budget: u64) {
        let Some((family, ops)) = self.word_candidates(id) else { return };
        for op in ops {
            let Ok(op) = self.transaction(0, budget, |c| c.justify_word(id, family, op)) else { continue };
            self.register_word_op(id, family, op);
            return;
        }
    }
}

impl Checker<'_> {
    /// Check the equations for one operation, and return it with its tables.
    /// They hold for every known word by induction on its length. The unknowns
    /// are `k`, the words `t` and `u` of width `k`, `y` of width 0 and `z` of
    /// width `k + 1`, the number `x`, the bits `b` and `c`, and the gate `g`.
    fn justify_word(&mut self, id: u32, family: u32, op: WordOp) -> Result<WordOp> {
        let w = self.db.word_type(family).ok_or(Error::Mismatch)?;
        let f = self.db.constant(id, &[])?;
        let [of, nil, cons, bits] = [family, w.nil, w.cons, w.bit].map(|i| self.db.constant(i, &[]));
        let (of, nil, cons, bits) = (of?, nil?, cons?, bits?);
        let table = [self.db.constant(w.bit + 1, &[])?, self.db.constant(w.bit + 2, &[])?];
        let nat = self.db.make(Nat, &[])?;
        let zero = self.db.make(Zero, &[])?;
        let one = self.db.make(Succ, &[zero])?;
        self.enter_local(nat)?;
        for i in 0..2 {
            let k = self.db.var(i)?;
            let ty = self.call(of, &[k])?;
            self.enter_local(ty)?;
        }
        let ty = self.call(of, &[zero])?;
        self.enter_local(ty)?;
        let k = self.db.var(3)?;
        let next = self.db.make(Succ, &[k])?;
        let ty = self.call(of, &[next])?;
        self.enter_local(ty)?;
        self.enter_local(nat)?;
        self.enter_local(bits)?;
        self.enter_local(bits)?;
        let gate = self.db.make(Pi, &[bits, bits])?;
        let gate = self.db.make(Pi, &[bits, gate])?;
        self.enter_local(gate)?;
        let v = (0..9).rev().map(|i| self.db.var(i)).collect::<Result<Vec<_>>>()?;
        let [k, t, u, y, z, x, b, c, g] = v[..] else { return Err(Error::InvalidBlock) };
        let sk = self.db.make(Succ, &[k])?;
        let ssk = self.db.make(Succ, &[sk])?;
        match op {
            WordOp::OfNat => {
                // f 0 x = nil, and f (Succ k) x matches or projects `d x` for a
                // justified `digit` shortcut `d`.
                let l = self.call(f, &[zero, x])?;
                self.agree(l, nil)?;
                let l = self.call(f, &[sk, x])?;
                for d in self.db.shortcuts(Op::Digit) {
                    for r in self.of_nat_steps(d, f, of, cons, bits, nat, k, sk, x, table)? {
                        if self.agree(l, r).is_ok() { return Ok(op); }
                    }
                }
                return Err(Error::Mismatch);
            }
            WordOp::ToNat => {
                // f 0 nil = 0, and f (Succ k) (cons k b t) = 2 * r + b (or b + 2 * r),
                // where `r = f k t` and `2 * r` is `r + r`, `mul r 2`, or `mul 2 r`.
                let l = self.call(f, &[zero, nil])?;
                self.agree(l, zero)?;
                let r = self.call(f, &[k, t])?;
                let two = self.db.make(Succ, &[one])?;
                let mut twices = vec![self.db.sum(r, r)?];
                for mul in self.db.shortcuts(Op::Mul) {
                    let mul = self.db.constant(mul, &[])?;
                    twices.push(self.call(mul, &[r, two])?);
                    twices.push(self.call(mul, &[two, r])?);
                }
                let w0 = self.call(cons, &[k, table[0], t])?;
                let w1 = self.call(cons, &[k, table[1], t])?;
                let (l0, l1) = (self.call(f, &[sk, w0])?, self.call(f, &[sk, w1])?);
                for twice in twices {
                    let s_twice = self.db.make(Succ, &[twice])?;
                    let pairs = [
                        (self.db.sum(twice, zero)?, self.db.sum(twice, one)?),
                        (twice, s_twice),
                    ];
                    for (r0, r1) in pairs {
                        if self.agree(l0, r0).is_ok() && self.agree(l1, r1).is_ok() {
                            return Ok(op);
                        }
                    }
                }
                return Err(Error::Mismatch);
            }
            WordOp::Get => {
                // f 0 nil x = 0, f _ (cons k b t) 0 = b, and f _ (cons k b t) (Succ x) = f k t x.
                let l = self.call(f, &[zero, nil, x])?;
                self.agree(l, table[0])?;
                let (w, sx) = (self.call(cons, &[k, b, t])?, self.db.make(Succ, &[x])?);
                let l = self.call(f, &[sk, w, zero])?;
                self.agree(l, b)?;
                let (l, r) = (self.call(f, &[sk, w, sx])?, self.call(f, &[k, t, x])?);
                self.agree(l, r)?;
            }
            WordOp::Zip => {
                // f 0 g nil y = nil, and
                // f _ g (cons k b t) (cons k c u) = cons k (g b c) (f k g t u).
                let l = self.call(f, &[zero, g, nil, y])?;
                self.agree(l, nil)?;
                let (l, r) = (self.call(cons, &[k, b, t])?, self.call(cons, &[k, c, u])?);
                let l = self.call(f, &[sk, g, l, r])?;
                let (first, rest) = (self.call(g, &[b, c])?, self.call(f, &[k, g, t, u])?);
                let r = self.call(cons, &[k, first, rest])?;
                self.agree(l, r)?;
            }
            WordOp::Map(_) => {
                // f 0 nil = nil, and f _ (cons k b t) = cons k (table b) (f k t).
                let l = self.call(f, &[zero, nil])?;
                self.agree(l, nil)?;
                let (mut out, rest) = (0, self.call(f, &[k, t])?);
                for (i, b) in table.into_iter().enumerate() {
                    let l = self.call(cons, &[k, b, t])?;
                    let l = self.call(f, &[sk, l])?;
                    let (o, _) = self.first(l, w)?;
                    let r = self.call(cons, &[k, table[usize::from(o)], rest])?;
                    self.agree(l, r)?;
                    out |= u8::from(o) << i;
                }
                return Ok(WordOp::Map(out));
            }
            WordOp::Scan { .. } => {
                // f 0 nil y c = nil, and
                // f _ (cons k b t) (cons k d u) s = cons k (out b d s) (f k t u (next b d s)).
                let l = self.call(f, &[zero, nil, y, c])?;
                self.agree(l, nil)?;
                let (mut out, mut next) = (0, 0);
                for case in 0..8 {
                    let [b, d, s] = [0, 1, 2].map(|i| table[case >> i & 1]);
                    let (l, r) = (self.call(cons, &[k, b, t])?, self.call(cons, &[k, d, u])?);
                    let l = self.call(f, &[sk, l, r, s])?;
                    let (o, _) = self.first(l, w)?;
                    let mut found = false;
                    for (n, s) in table.into_iter().enumerate() {
                        let rest = self.call(f, &[k, t, u, s])?;
                        let r = self.call(cons, &[k, table[usize::from(o)], rest])?;
                        if !found && self.agree(l, r).is_ok() {
                            found = true;
                            next |= (n as u8) << case;
                        }
                    }
                    if !found { return Err(Error::Mismatch); }
                    out |= u8::from(o) << case;
                }
                return Ok(WordOp::Scan { out, next });
            }
            WordOp::Up(_) => {
                // f 0 nil = nil, and f 1 (cons 0 b nil) = cons 0 fill nil.
                let l = self.call(f, &[zero, nil])?;
                self.agree(l, nil)?;
                let l = self.call(cons, &[zero, b, nil])?;
                let l = self.call(f, &[one, l])?;
                let (fill, _) = self.first(l, w)?;
                let low = table[usize::from(fill)];
                let r = self.call(cons, &[zero, low, nil])?;
                self.agree(l, r)?;
                // If f _ z = cons k fill s, then
                // f _ (cons (Succ k) b z) = cons (Succ k) fill (cons k b s).
                let l = self.call(f, &[sk, z])?;
                let (_, s) = self.first(l, w)?;
                let r = self.call(cons, &[k, low, s])?;
                self.agree(l, r)?;
                let w = self.call(cons, &[sk, b, z])?;
                let l = self.call(f, &[ssk, w])?;
                let r = self.call(cons, &[k, b, s])?;
                let r = self.call(cons, &[sk, low, r])?;
                self.agree(l, r)?;
                return Ok(WordOp::Up(fill));
            }
            WordOp::Down(_) => {
                // f 0 nil = nil, and f 1 (cons 0 b nil) = cons 0 (table b) nil.
                let l = self.call(f, &[zero, nil])?;
                self.agree(l, nil)?;
                let mut top = 0;
                for (i, b) in table.into_iter().enumerate() {
                    let l = self.call(cons, &[zero, b, nil])?;
                    let l = self.call(f, &[one, l])?;
                    let (o, _) = self.first(l, w)?;
                    let r = self.call(cons, &[zero, table[usize::from(o)], nil])?;
                    self.agree(l, r)?;
                    top |= u8::from(o) << i;
                }
                // With w = cons k c t, f _ (cons (Succ k) b w) = cons (Succ k) c (f _ w).
                let w = self.call(cons, &[k, c, t])?;
                let (l, rest) = (self.call(cons, &[sk, b, w])?, self.call(f, &[sk, w])?);
                let (l, r) = (self.call(f, &[ssk, l])?, self.call(cons, &[sk, c, rest])?);
                self.agree(l, r)?;
                return Ok(WordOp::Down(top));
            }
        }
        Ok(op)
    }
}

impl Checker<'_> {
    /// Candidate RHS expressions for `f (Succ k) x` built from a justified
    /// `Op::Digit` shortcut `d` (either a two-field `Pair` struct or a tagged
    /// two-constructor inductive like `HalfStep`).
    #[allow(clippy::too_many_arguments)]
    fn of_nat_steps(
        &mut self,
        d: u32,
        f: E,
        of: E,
        cons: E,
        bits: E,
        nat: E,
        k: E,
        sk: E,
        x: E,
        table: [E; 2],
    ) -> Result<Vec<E>> {
        match self.parts(d, Op::Digit)? {
            fast::Parts::Pair(pack, parities) => {
                for (b, want) in parities.into_iter().zip(table) {
                    let b = self.quote_delayed(b)?;
                    if self.agree(b, want).is_err() { return Ok(vec![]); }
                }
                let (head, params) = self.vm.spine(pack);
                let Val::Const(ctor, ls) = self.vm.val(head) else { return Ok(vec![]) };
                let Some(&Kind::Ctor { rec, .. }) = self.db.kinds.get(&ctor) else { return Ok(vec![]) };
                if !matches!(self.db.kinds.get(&rec), Some(Kind::Struct { fields: 2, .. })) { return Ok(vec![]); }
                let d = self.db.constant(d, &[])?;
                let digit = self.call(d, &[x])?;
                let mut out = [digit; 2];
                for (j, out) in out.iter_mut().enumerate() {
                    let mut p = self.vm.done(Val::Const(rec + 2 + j as u32, ls))?;
                    for &a in &params { p = self.vm.apply(p, a)?; }
                    let p = self.quote_delayed(p)?;
                    *out = self.call(p, &[digit])?;
                }
                let rest = self.call(f, &[k, out[0]])?;
                Ok(vec![self.call(cons, &[k, out[1], rest])?])
            }
            fast::Parts::Tagged([e_val, o_val]) => {
                let (e_head, e_params) = self.vm.spine(e_val);
                let (o_head, o_params) = self.vm.spine(o_val);
                let (Val::Const(e_ctor, e_ls), Val::Const(o_ctor, o_ls)) = (self.vm.val(e_head), self.vm.val(o_head)) else {
                    return Ok(vec![]);
                };
                if e_ls != o_ls || e_params.len() != o_params.len() { return Ok(vec![]); }
                let (rec, e_minor, o_minor) = match (self.db.kinds.get(&e_ctor), self.db.kinds.get(&o_ctor)) {
                    (
                        Some(Kind::Ctor { rec: er, minor: em, fields: ef }),
                        Some(Kind::Ctor { rec: or, minor: om, fields: of_ }),
                    ) if er == or
                        && ef.len() == 1
                        && of_.len() == 1
                        && matches!(ef[0], FieldDecl::Plain(_))
                        && matches!(of_[0], FieldDecl::Plain(_)) =>
                    {
                        (*er, *em, *om)
                    }
                    _ => return Ok(vec![]),
                };
                let Some(&Kind::Rec { params, prefix, indices: 0, .. }) = self.db.kinds.get(&rec) else {
                    return Ok(vec![]);
                };
                if params != e_params.len() || prefix != params + 3 { return Ok(vec![]); }
                let (Some(ei), Some(oi)) = (e_minor.checked_sub(params + 1), o_minor.checked_sub(params + 1)) else {
                    return Ok(vec![]);
                };
                if ei >= 2 || oi >= 2 || ei == oi { return Ok(vec![]); }
                let mut quoted_params = Vec::with_capacity(params);
                for (&ep, &op) in e_params.iter().zip(&o_params) {
                    let (qe, qo) = (self.quote_delayed(ep)?, self.quote_delayed(op)?);
                    if self.agree(qe, qo).is_err() { return Ok(vec![]); }
                    quoted_params.push(qe);
                }
                let base_levels: Vec<LevelId> = self.vm.levels(e_ls).iter().copied().map(LevelId).collect();
                let d = self.db.constant(d, &[])?;
                let digit = self.call(d, &[x])?;
                let digit_ty = self.infer_value(digit)?;
                let digit_ty = self.quote_delayed(digit_ty)?;
                let elim = |c: &mut Self, res_ty: E, e_branch: E, o_branch: E| -> Result<E> {
                    let mut ls = base_levels.clone();
                    ls.push(c.sort_of(res_ty)?);
                    let rec_const = c.db.constant(rec, &ls)?;
                    let res_body = c.db.shift(res_ty, 1, 0)?;
                    let motive = c.db.make(Lam, &[digit_ty, res_body])?;
                    let mut minors = [e_branch, o_branch];
                    minors[ei] = e_branch;
                    minors[oi] = o_branch;
                    let mut args = quoted_params.clone();
                    args.push(motive);
                    args.extend(minors);
                    args.push(digit);
                    c.call(rec_const, &args)
                };
                // 1) Direct single-pass match: `match d x { Even(q) => cons k 0 (f k q), Odd(q) => cons k 1 (f k q) }`.
                let w_sk = self.call(of, &[sk])?;
                let k1 = self.db.shift(k, 1, 0)?;
                let q = self.db.var(0)?;
                let f_kq = self.call(f, &[k1, q])?;
                let e_body = self.call(cons, &[k1, table[0], f_kq])?;
                let o_body = self.call(cons, &[k1, table[1], f_kq])?;
                let e_branch = self.db.make(Lam, &[nat, e_body])?;
                let o_branch = self.db.make(Lam, &[nat, o_body])?;
                let direct = elim(self, w_sk, e_branch, o_branch)?;
                // 2) CPS single-occurrence form:
                // `(match d x { Even(q) => λ g => g 0 q, Odd(q) => λ g => g 1 q }) (λ b q => cons k b (f k q))`.
                let w_sk1 = self.db.shift(w_sk, 1, 0)?;
                let w_sk2 = self.db.shift(w_sk, 2, 0)?;
                let g_ty_inner = self.db.make(Pi, &[nat, w_sk2])?;
                let g_ty = self.db.make(Pi, &[bits, g_ty_inner])?;
                let cps_ty = self.db.make(Pi, &[g_ty, w_sk1])?;
                let g_ty1 = self.db.shift(g_ty, 1, 0)?;
                let g_var = self.db.var(0)?;
                let q1 = self.db.var(1)?;
                let cps_e_inner = self.call(g_var, &[table[0], q1])?;
                let cps_o_inner = self.call(g_var, &[table[1], q1])?;
                let cps_e_lam = self.db.make(Lam, &[g_ty1, cps_e_inner])?;
                let cps_o_lam = self.db.make(Lam, &[g_ty1, cps_o_inner])?;
                let cps_e = self.db.make(Lam, &[nat, cps_e_lam])?;
                let cps_o = self.db.make(Lam, &[nat, cps_o_lam])?;
                let cps_elim = elim(self, cps_ty, cps_e, cps_o)?;
                let k2 = self.db.shift(k, 2, 0)?;
                let b1 = self.db.var(1)?;
                let q0 = self.db.var(0)?;
                let f_kq0 = self.call(f, &[k2, q0])?;
                let cont_body = self.call(cons, &[k2, b1, f_kq0])?;
                let cont_inner = self.db.make(Lam, &[nat, cont_body])?;
                let cont = self.db.make(Lam, &[bits, cont_inner])?;
                let cps = self.call(cps_elim, &[cont])?;
                // 3) Split form: `cons k (odd (d x)) (f k (half (d x)))`.
                let odd_e = self.db.make(Lam, &[nat, table[0]])?;
                let odd_o = self.db.make(Lam, &[nat, table[1]])?;
                let odd = elim(self, bits, odd_e, odd_o)?;
                let id_nat = self.db.make(Lam, &[nat, q])?;
                let half = elim(self, nat, id_nat, id_nat)?;
                let rest = self.call(f, &[k, half])?;
                let split = self.call(cons, &[k, odd, rest])?;
                Ok(vec![direct, cps, split])
            }
        }
    }
    /// The lowest bit of a word that isn't empty, which must be known, and
    /// the rest of it.
    fn first(&mut self, e: E, w: WordType) -> Result<(bool, E)> {
        let t = self.delay(e, self.vm.env())?;
        let v = self.force(t)?;
        let v = self.open(v)?;
        let (b, rest) = self.uncons(v, w).ok_or(Error::Mismatch)?;
        let b = self.force(b)?;
        let b = w.read(self.vm.val(b)).ok_or(Error::Mismatch)?;
        Ok((b, self.quote_delayed(rest)?))
    }
    fn uncons(&self, v: V, w: WordType) -> Option<(T, T)> {
        let Val::App { f, x: rest, head, n: 3 } = self.vm.val(v) else { return None };
        let Val::App { x: b, .. } = self.vm.val(f) else { return None };
        (self.vm.val(head) == Val::Const(w.cons, 0)).then_some((b, rest))
    }

    /// Demand every bit of a word, and hold it packed if they are all known.
    pub(super) fn whole(&mut self, t: T, family: u32, stack: &mut Vec<Frame>) -> State {
        match self.vm.known(t) {
            Some(v) if matches!(self.vm.val(v), Val::Word(_)) || self.vm.partial.contains(&t) => State::Return(v),
            _ => {
                stack.push(Frame::Whole { family, word: t, at: t, bit: false });
                State::Force(t)
            }
        }
    }
    /// Having found the value of `at`, a tail of `word`, or of its lowest
    /// bit, go on to the next.
    pub(super) fn walk(&mut self, frame: Frame, v: V, stack: &mut Vec<Frame>) -> Result<State> {
        let Frame::Whole { family, word, at, bit } = frame else { return Err(Error::InvalidBlock) };
        // It may come packed already.
        if at == word && matches!(self.vm.val(v), Val::Word(_)) { return Ok(State::Return(v)); }
        let w = self.db.words[&family];
        let head = self.vm.known(at).ok_or(Error::InvalidBlock)?;
        let next = if bit {
            w.read(self.vm.val(v)).and_then(|_| self.uncons(head, w)).map(|(_, rest)| (rest, false))
        } else if matches!(self.vm.val(v), Val::Word(_)) || self.vm.val(v) == Val::Const(w.nil, 0) {
            if let Some(v) = self.pack(family, w, word)? {
                self.vm.replace(word, v);
                return Ok(State::Return(v));
            }
            None
        } else {
            self.uncons(v, w).map(|(b, _)| (b, true))
        };
        let Some((next, bit)) = next else {
            // Some bit is unknown, or there are too many. Leave the word as it was.
            self.vm.partial.insert(word);
            return Ok(State::Return(self.force(word)?));
        };
        stack.push(Frame::Whole { family, word, at: if bit { at } else { next }, bit });
        Ok(State::Force(next))
    }
    /// Pack a word whose bits have all been worked out, unless it's too long.
    fn pack(&mut self, family: u32, w: WordType, mut t: T) -> Result<Option<V>> {
        let mut bits = vec![];
        loop {
            let v = self.vm.known(t).ok_or(Error::InvalidBlock)?;
            if let Val::Word(rest) = self.vm.val(v) {
                let n = self.vm.words(rest.bits);
                bits.extend((0..rest.width).map(|i| bit(&n, i)));
                break;
            }
            let Some((b, rest)) = self.uncons(v, w) else { break };
            let b = self.vm.known(b).ok_or(Error::InvalidBlock)?;
            bits.push(w.read(self.vm.val(b)).ok_or(Error::InvalidBlock)?);
            t = rest;
        }
        let Some(width) = u32::try_from(bits.len()).ok().filter(|&n| n <= MAX_WIDTH) else { return Ok(None) };
        self.word(family, width, bits.into_iter()).map(Some)
    }
    /// Loops over bits pay for their length.
    fn word(&mut self, family: u32, width: u32, bits: impl Iterator<Item = bool>) -> Result<V> {
        self.f.charge(width as usize / 16)?;
        let bits = self.vm.number(collect(bits.take(width as usize)))?;
        self.vm.value(Val::Word(Word { family, width, bits }))
    }
    fn bit_value(&mut self, w: WordType, bit: bool) -> Result<V> { self.vm.value(w.value(bit)) }

    /// Show the constructor of a packed word, for eliminators.
    pub(super) fn open(&mut self, v: V) -> Result<V> {
        let Val::Word(Word { family, width, bits }) = self.vm.val(v) else { return Ok(v) };
        let w = self.db.words[&family];
        if width == 0 { return self.vm.value(Val::Const(w.nil, 0)); }
        let n = self.vm.words(bits);
        let rest = self.word(family, width - 1, (1..width).map(|i| bit(&n, i)))?;
        let width = self.vm.value(Val::Lit(Num::Small(u64::from(width - 1))))?;
        let first = self.bit_value(w, bit(&n, 0))?;
        let head = self.vm.value(Val::Const(w.cons, 0))?;
        let mut f = head;
        for (n, x) in (1..).zip([width, first, rest]) {
            let x = self.vm.settled(x)?;
            f = self.vm.value(Val::App { f, x, head, n })?;
        }
        Ok(f)
    }
    /// Pack a value to compare it with a packed word.
    pub(super) fn packed_like(&mut self, v: V, like: Word) -> Result<V> {
        let t = self.vm.settled(v)?;
        let mut stack = vec![];
        let state = self.whole(t, like.family, &mut stack);
        self.run(state, stack)
    }
    pub(super) fn word_ty(&mut self, w: Word) -> Result<T> {
        let family = self.vm.done(Val::Const(w.family, 0))?;
        let width = self.vm.done(Val::Lit(Num::Small(u64::from(w.width))))?;
        self.vm.apply(family, width)
    }
    /// Write a word as its constructor, with the rest as a converted number.
    pub(super) fn quote_word(&mut self, v: Word) -> Result<E> {
        let w = self.db.words[&v.family];
        let n = self.vm.words(v.bits);
        // Without a visible conversion, write out every bit.
        let short = w.of_nat.filter(|&id| v.width > 1 && (id as usize) < self.db.prefix.len() && !self.db.is_vacant(id));
        let mut e = self.db.constant(w.nil, &[])?;
        if let Some(of_nat) = short {
            let of_nat = self.db.constant(of_nat, &[])?;
            let width = self.db.literal(u64::from(v.width - 1))?;
            let rest = self.db.number(&collect((1..v.width).map(|i| bit(&n, i))))?;
            e = self.call(of_nat, &[width, rest])?;
        }
        let cons = self.db.constant(w.cons, &[])?;
        for i in (0..if short.is_some() { 1 } else { v.width }).rev() {
            let width = self.db.literal(u64::from(v.width - 1 - i))?;
            let b = self.db.constant(w.bit + 1 + u32::from(bit(&n, i)), &[])?;
            e = self.call(cons, &[width, b, e])?;
        }
        Ok(e)
    }

    /// Whether a width is 0, or a word is empty.
    pub(super) fn no_bits(&self, v: V) -> bool {
        matches!(self.vm.val(v), Val::Word(Word { width: 0, .. })) || self.vm.split(v) == Some((ZERO, None))
    }
    /// Whether an argument is known well enough.
    pub(super) fn has(&self, want: Want, family: u32, v: V) -> bool {
        match want {
            Want::Number => matches!(self.vm.split(v), Some((_, None))),
            Want::Word => matches!(self.vm.val(v), Val::Word(w) if w.family == family),
            Want::Bit => self.db.words[&family].read(self.vm.val(v)).is_some(),
        }
    }
    /// What a gate gives for each pair of bits, not worked out yet.
    fn gate(&mut self, w: WordType, g: T) -> Result<[T; 4]> {
        if let Some(&cases) = self.vm.gates.get(&g) { return Ok(cases); }
        let mut cases = [g; 4];
        for (i, case) in cases.iter_mut().enumerate() {
            for b in [i & 1 == 1, i & 2 == 2] {
                let b = self.vm.done(w.value(b))?;
                *case = self.vm.apply(*case, b)?;
            }
        }
        self.vm.gates.insert(g, cases);
        Ok(cases)
    }
    /// The next thing to work out for a gate, after both words. Only pairs
    /// that occur are tried.
    pub(super) fn next_case(&mut self, family: u32, xs: [T; 4]) -> Result<Option<T>> {
        let w = self.db.words[&family];
        let [Some((a, m)), Some((b, _))] = [xs[2], xs[3]].map(|t| self.known_word(t)) else { return Err(Error::InvalidBlock) };
        let cases = self.gate(w, xs[1])?;
        self.f.charge(m as usize / 64)?;
        Ok((0..4).filter(|&i| self.vm.known(cases[i]).is_none())
            .find(|&i| matching(&a, &b, m, i).any(|w| w != 0)).map(|i| cases[i]))
    }
    fn known_word(&self, t: T) -> Option<(Vec<u64>, u32)> {
        let Val::Word(w) = self.vm.val(self.vm.known(t)?) else { return None };
        Some((self.vm.words(w.bits), w.width))
    }
    fn known_number(&self, t: T) -> Option<Num> { self.vm.split(self.vm.known(t)?).map(|p| p.0) }
    /// The answer once every argument is known. `None` means to unfold the
    /// definition instead.
    pub(super) fn compute_word(&mut self, family: u32, op: WordOp, xs: [T; 4]) -> Result<Option<V>> {
        let w = self.db.words[&family];
        if op == WordOp::OfNat {
            let Some(Num::Small(n)) = self.known_number(xs[0]) else { return Ok(None) };
            // At width 0, the number may be anything.
            let x = if n == 0 { ZERO } else { self.known_number(xs[1]).ok_or(Error::InvalidBlock)? };
            let Some(n) = u32::try_from(n).ok().filter(|&n| n <= MAX_WIDTH) else { return Ok(None) };
            let x = self.vm.words(x);
            return self.word(family, n, (0..n).map(|i| bit(&x, i))).map(Some);
        }
        let (xa, n) = self.known_word(xs[op.wants()[0].0]).ok_or(Error::InvalidBlock)?;
        let a = |i| bit(&xa, i);
        Ok(Some(match op {
            WordOp::OfNat => return Ok(None),
            WordOp::ToNat => {
                let n = self.vm.number(xa)?;
                self.vm.value(Val::Lit(n))?
            }
            WordOp::Get => {
                let i = if n == 0 { None } else { self.known_number(xs[2]) };
                let b = matches!(i, Some(Num::Small(i)) if i < u64::from(n) && a(i as u32));
                self.bit_value(w, b)?
            }
            WordOp::Map(table) => self.word(family, n, (0..n).map(|i| entry(table, a(i).into())))?,
            WordOp::Up(fill) => self.word(family, n, (0..n).map(|i| if i == 0 { fill } else { a(i - 1) }))?,
            WordOp::Down(top) => self.word(family, n, (0..n).map(|i| if i + 1 < n { a(i + 1) } else { entry(top, a(i).into()) }))?,
            WordOp::Zip | WordOp::Scan { .. } if n == 0 => self.word(family, 0, std::iter::empty())?,
            WordOp::Zip => {
                let (b, _) = self.known_word(xs[3]).ok_or(Error::InvalidBlock)?;
                let mut out = vec![0; n.div_ceil(64) as usize];
                for (i, t) in self.gate(w, xs[1])?.into_iter().enumerate() {
                    // A case that wasn't worked out doesn't occur.
                    let Some(v) = self.vm.known(t) else { continue };
                    let Some(on) = w.read(self.vm.val(v)) else { return Ok(None) };
                    if on {
                        for (o, m) in out.iter_mut().zip(matching(&xa, &b, n, i)) { *o |= m; }
                    }
                }
                self.f.charge(n as usize / 64)?;
                while out.last() == Some(&0) { out.pop(); }
                let bits = self.vm.number(out)?;
                self.vm.value(Val::Word(Word { family, width: n, bits }))?
            }
            WordOp::Scan { out, next } => {
                let (b, _) = self.known_word(xs[2]).ok_or(Error::InvalidBlock)?;
                let carry = self.vm.known(xs[3]).and_then(|v| w.read(self.vm.val(v)));
                let mut carry = carry.ok_or(Error::InvalidBlock)?;
                self.word(family, n, (0..n).map(|i| {
                    let case = usize::from(a(i)) | usize::from(bit(&b, i)) << 1 | usize::from(carry) << 2;
                    carry = entry(next, case);
                    entry(out, case)
                }))?
            }
        }))
    }
}
