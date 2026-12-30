//! Fast operations, here multiplication, powers and division. A definition gets a shortcut only after
//! the fixed equations below hold for it by ordinary conversion, on unknowns.
//! Each shortcut then stands for a derivation that uses those equations once
//! per step, by induction on a known number. It adds no rule.
//!
//! Nobody has to say which definition is which. One of the right shape is
//! tried when it's added, and stays an ordinary definition if it doesn't fit.
//! Addition, subtraction and comparisons need no equations: `value.rs` takes
//! their steps together.
use super::*;
use value::{Frame, Num, State, T, V, Val, ZERO};
use words::{Want, WordOp};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::arena) enum Op {
    /// `mul a b` is the product.
    Mul,
    /// `pow a n` is `a` to the power `n`.
    Pow,
    /// `divmod n d` packs the quotient and the remainder.
    DivMod,
    /// `digit n` packs half of `n`, rounded down, and whether `n` is odd.
    Digit,
    /// An operation on this word type. See `words.rs`.
    Word(u32, WordOp),
}
/// What trying a definition may cost. It isn't charged to the declaration.
const BUDGET: u64 = 100_000;
/// How many other shortcuts [Checker::parts] may go through, each on top of the
/// last on the Rust stack. A definition that needs more gets no shortcut, so
/// using one never needs more either.
const CHAIN: u32 = 16;

impl Op {
    pub fn arity(self) -> usize {
        match self {
            Op::Digit => 1,
            Op::Mul | Op::Pow | Op::DivMod => 2,
            Op::Word(_, op) => op.arity(),
        }
    }
    /// The arguments to work out, in order.
    pub(super) fn wants(self) -> &'static [(usize, Want)] {
        match self {
            Op::Digit => &[(0, Want::Number)],
            Op::Mul | Op::DivMod => &[(0, Want::Number), (1, Want::Number)],
            Op::Pow => &[(1, Want::Number), (0, Want::Number)],
            Op::Word(_, op) => op.wants(),
        }
    }
    /// Take this operation's arguments, if they are all there.
    pub(super) fn take(self, stack: &mut Vec<Frame>) -> Option<[T; 4]> {
        let n = self.arity();
        let &Frame::Arg(first) = stack.last()? else { return None };
        let mut xs = [first; 4];
        for (i, x) in xs.iter_mut().enumerate().take(n).skip(1) {
            let &Frame::Arg(t) = stack.get(stack.len().checked_sub(i + 1)?)? else { return None };
            *x = t;
        }
        stack.truncate(stack.len() - n);
        Some(xs)
    }
}

impl Arena {
    /// Whether this definition has a shortcut on numbers.
    pub fn shortcut(&self, id: u32) -> bool { self.fast.get(&id).is_some_and(|op| !matches!(op, Op::Word(..))) }
    /// Whether this definition has a shortcut on machine words.
    pub fn word_shortcut(&self, id: u32) -> bool { matches!(self.fast.get(&id), Some(Op::Word(..))) }
    /// Whether this definition has a shortcut that ends in a number or a bit.
    pub fn counts(&self, id: u32) -> bool {
        self.fast.get(&id).is_some_and(|op| matches!(op, Op::Word(_, WordOp::ToNat | WordOp::Get)) || !matches!(op, Op::Word(..)))
    }
    /// The definitions with this shortcut that come before the next slot. A
    /// slot that is filled late can't use the ones after it.
    pub(super) fn shortcuts(&self, op: Op) -> Vec<u32> {
        let mut ids: Vec<_> = self.fast.iter().filter(|&(&i, &x)| x == op && (i as usize) < self.prefix.len()).map(|(&i, _)| i).collect();
        ids.sort();
        ids
    }
    /// The operation a definition could be: a recursion on its first number,
    /// or for a power on its second.
    fn candidate(&self, id: u32) -> Option<Op> {
        let entry = &self.prefix[id as usize];
        let (mut e, mut ty, mut arity) = (entry.body?, entry.ty, 0);
        if entry.params != 0 { return None; }
        while let Node { tag: Lam, operands: [dom, body, ..], .. } = self.node(e) {
            let Node { tag: Pi, operands: [_, cod, ..], .. } = self.node(ty) else { return None };
            if self.node(E(dom)).tag != Nat { return None; }
            (e, ty, arity) = (E(body), E(cod), arity + 1);
        }
        let Node { tag: ElimNat, operands: [.., target], .. } = self.node(e) else { return None };
        let n = self.node(E(target));
        if n.tag != Var { return None; }
        let first = n.operands[0] + 1 == arity;
        match arity {
            1 if first => Some(Op::Digit),
            2 if n.operands[0] == 0 && self.node(ty).tag == Nat => Some(Op::Pow),
            _ if !first => None,
            2 if self.node(ty).tag == Nat => Some(Op::Mul),
            2 => Some(Op::DivMod),
            _ => None,
        }
    }
    /// Call this once `id` is published. Published definitions are never taken
    /// back, so an entry can't end up on a different one.
    pub(super) fn recognize(&mut self, id: u32) {
        if let Some(op) = self.candidate(id)
            && self.transaction(0, BUDGET, |c| c.justify(id, op)).is_ok()
        {
            self.fast.insert(id, op);
            return;
        }
        self.recognize_word(id, BUDGET);
    }
}

/// How a fast operation packs its answers: a pair constructor with two parity
/// tags (or a remainder), or two tagged constructors taking the quotient alone.
#[derive(Clone, Copy)]
pub(super) enum Parts {
    Pair(V, [T; 2]),
    Tagged([V; 2]),
}

impl Checker<'_> {
    pub(super) fn call(&mut self, f: E, xs: &[E]) -> Result<E> {
        xs.iter().try_fold(f, |f, &x| self.db.make(App, &[f, x]))
    }
    /// Both sides have the same type and are equal by conversion.
    pub(super) fn agree(&mut self, a: E, b: E) -> Result<()> {
        let ty = self.infer_value(a)?;
        self.check_value(b, ty)?;
        let (x, y) = (self.delay(a, self.vm.env())?, self.delay(b, self.vm.env())?);
        if self.same_term(x, y, ty)? { Ok(()) } else { Err(Error::Mismatch) }
    }
    /// `e` with the current variables, outermost first, replaced by `xs`.
    fn at(&mut self, e: E, xs: &[E]) -> Result<E> {
        let mut env = self.vm.root(0);
        for &x in xs {
            let x = self.delay(x, self.vm.env())?;
            env = self.vm.extend(env, x)?;
        }
        let e = self.delay(e, env)?;
        self.quote_delayed(e)
    }

    /// The equations. `n`, `p`, `q`, `r` and `y` are unknown numbers. Terms
    /// found by evaluating are only guesses, and the equations must confirm
    /// every one. Two hold by the way their terms are found, and are checked
    /// anyway: unfolding `f (Succ n)`, and splitting a step into `pick (full p r)`.
    fn justify(&mut self, id: u32, op: Op) -> Result<()> {
        let f = self.db.constant(id, &[])?;
        let nat = self.db.make(Nat, &[])?;
        let zero = self.db.make(Zero, &[])?;
        let count = if op == Op::DivMod { 4 } else { 2 };
        for _ in 0..count { self.enter_local(nat)?; }
        let v = (0..count).rev().map(|i| self.db.var(i)).collect::<Result<Vec<_>>>()?;
        let next = v.iter().map(|&x| self.db.make(Succ, &[x])).collect::<Result<Vec<_>>>()?;
        if op == Op::Mul {
            // mul 0 y = 0, and mul (Succ n) y = y + mul n y.
            let ([n, y], sn) = ([v[0], v[1]], next[0]);
            let l = self.call(f, &[zero, y])?;
            self.agree(l, zero)?;
            let (l, r) = (self.call(f, &[sn, y])?, self.call(f, &[n, y])?);
            let r = self.db.sum(y, r)?;
            return self.agree(l, r);
        }
        if op == Op::Pow {
            // pow a 0 = 1, and pow a (Succ n) = mul (pow a n) a, or the other
            // way around, for a `mul` that has passed.
            let ([a, n], sn) = ([v[0], v[1]], next[1]);
            let (l, one) = (self.call(f, &[a, zero])?, self.db.make(Succ, &[zero])?);
            self.agree(l, one)?;
            let (l, r) = (self.call(f, &[a, sn])?, self.call(f, &[a, n])?);
            for mul in self.db.shortcuts(Op::Mul) {
                let mul = self.db.constant(mul, &[])?;
                for xs in [[r, a], [a, r]] {
                    let r = self.call(mul, &xs)?;
                    if self.agree(l, r).is_ok() { return Ok(()); }
                }
            }
            return Err(Error::Mismatch);
        }
        let parts = self.parts(id, op)?;
        if op == Op::Digit {
            // digit 0 = even 0, and digit (Succ n) = s (digit n), where
            // s (even q) = odd q and s (odd q) = even (Succ q).
            let ([n, q], [sn, sq]) = ([v[0], v[1]], [next[0], next[1]]);
            let (base, even, odd, next_even) = match parts {
                Parts::Pair(pack, bits) => {
                    let pack = self.quote(pack)?;
                    let [no, yes] = [self.quote_delayed(bits[0])?, self.quote_delayed(bits[1])?];
                    (
                        self.call(pack, &[zero, no])?,
                        self.call(pack, &[q, no])?,
                        self.call(pack, &[q, yes])?,
                        self.call(pack, &[sq, no])?,
                    )
                }
                Parts::Tagged([e, o]) => {
                    let (e, o) = (self.quote(e)?, self.quote(o)?);
                    (
                        self.call(e, &[zero])?,
                        self.call(e, &[q])?,
                        self.call(o, &[q])?,
                        self.call(e, &[sq])?,
                    )
                }
            };
            let l = self.call(f, &[zero])?;
            self.agree(l, base)?;
            let last = self.call(f, &[n])?;
            let s = self.step_of(last, n)?;
            let (l, r) = (self.call(f, &[sn])?, self.call(s, &[last])?);
            self.agree(l, r)?;
            let l = self.call(s, &[even])?;
            self.agree(l, odd)?;
            let l = self.call(s, &[odd])?;
            return self.agree(l, next_even);
        }
        let Parts::Pair(pack, _) = parts else { return Err(Error::Mismatch) };
        let made = self.head_of(pack);
        let pack = self.quote(pack)?;
        // divmod 0 d = (0, 0), and divmod (Succ n) 0 = (0, Succ n).
        let ([n, p, q, r], [sn, sp, sq, sr]) = ([v[0], v[1], v[2], v[3]], [next[0], next[1], next[2], next[3]]);
        let (l, e) = (self.call(f, &[zero, p])?, self.call(pack, &[zero, zero])?);
        self.agree(l, e)?;
        let (l, e) = (self.call(f, &[sn, zero])?, self.call(pack, &[zero, sn])?);
        self.agree(l, e)?;
        // divmod (Succ n) (Succ p) = s (divmod n (Succ p)).
        let last = self.call(f, &[n, sp])?;
        let s = self.step_of(last, n)?;
        let (l, e) = (self.call(f, &[sn, sp])?, self.call(s, &[last])?);
        self.agree(l, e)?;
        // A step on an unknown answer gives none itself. `divide_stuck` relies
        // on this to stop early, which could otherwise miss that terms agree.
        let t = self.delay(e, self.vm.env())?;
        let v = self.force(t)?;
        if self.head_of(v) == made { return Err(Error::Mismatch); }
        // s (q, r) = pick (full p r), where `full` says whether p <= r:
        let packed = self.call(pack, &[q, r])?;
        let stepped = self.call(s, &[packed])?;
        let t = self.delay(stepped, self.vm.env())?;
        let t = self.force(t)?;
        let Val::App { f: pick, x: full, .. } = self.vm.val(t) else { return Err(Error::Mismatch) };
        let (pick, full) = (self.quote(pick)?, self.quote_delayed(full)?);
        let e = self.call(pick, &[full])?;
        self.agree(stepped, e)?;
        // full 0 r = yes, full (Succ p) 0 = no, full (Succ p) (Succ r) = full p r.
        let one = self.db.make(Succ, &[zero])?;
        let (yes, no) = (self.at(full, &[zero; 4])?, self.at(full, &[zero, one, zero, zero])?);
        let l = self.at(full, &[n, zero, q, r])?;
        self.agree(l, yes)?;
        let l = self.at(full, &[n, sp, q, zero])?;
        self.agree(l, no)?;
        let l = self.at(full, &[n, sp, q, sr])?;
        self.agree(l, full)?;
        // pick yes = (Succ q, 0), and pick no = (q, Succ r).
        let (l, e) = (self.call(pick, &[yes])?, self.call(pack, &[sq, zero])?);
        self.agree(l, e)?;
        let (l, e) = (self.call(pick, &[no])?, self.call(pack, &[q, sr])?);
        self.agree(l, e)
    }
    fn head_of(&self, v: V) -> Val {
        match self.vm.val(v) { Val::App { head, .. } => self.vm.val(head), v => v }
    }
    /// The step of a recursion stopped at the unknown `n`, applied to `n`.
    fn step_of(&mut self, e: E, n: E) -> Result<E> {
        let t = self.delay(e, self.vm.env())?;
        let v = self.force(t)?;
        let Val::Node(ElimNat, [_, _, step, _]) = self.vm.val(v) else { return Err(Error::Mismatch) };
        let step = self.quote_delayed(step)?;
        self.call(step, &[n])
    }
    /// What answers are packed with, and the two parities for `digit`: read
    /// off the definition at 0 and 1, without the shortcut.
    pub(super) fn parts(&mut self, id: u32, op: Op) -> Result<Parts> {
        if let Some(&parts) = self.vm.parts.get(&id) { return Ok(parts); }
        if self.vm.chain == CHAIN { return Err(Error::Depth); }
        self.vm.chain += 1;
        let parts = self.read_parts(id, op);
        self.vm.chain -= 1;
        let parts = parts?;
        self.vm.parts.insert(id, parts);
        Ok(parts)
    }
    fn read_parts(&mut self, id: u32, op: Op) -> Result<Parts> {
        let body = self.db.prefix[id as usize].body.ok_or(Error::InvalidBlock)?;
        let mut found = vec![];
        for n in 0..2 {
            let n = self.vm.done(Val::Lit(Num::Small(n)))?;
            let mut t = self.delay(body, self.vm.root(0))?;
            for x in [n, n].into_iter().take(op.arity()) { t = self.vm.apply(t, x)?; }
            let v = self.force(t)?;
            let Val::App { f, x, .. } = self.vm.val(v) else { return Err(Error::Mismatch) };
            found.push((f, x));
        }
        if op == Op::Digit && self.head_of(found[0].0) != self.head_of(found[1].0) {
            return Ok(Parts::Tagged([found[0].0, found[1].0]));
        }
        let Val::App { f: pack, .. } = self.vm.val(found[0].0) else { return Err(Error::Mismatch) };
        Ok(Parts::Pair(pack, [found[0].1, found[1].1]))
    }

    /// `a` to the power `n`, which isn't 0, by squaring.
    fn power(&mut self, a: Num, n: Num) -> Result<Num> {
        if matches!(a, Num::Small(0 | 1)) { return Ok(a); }
        let Num::Small(mut n) = n else { return Err(Error::Overflow) };
        if a == Num::Small(2) { return self.pow2(n); }
        let (mut square, mut out) = (a, Num::Small(1));
        loop {
            if n & 1 == 1 { out = self.times(out, square)?; }
            n >>= 1;
            if n == 0 { return Ok(out); }
            square = self.times(square, square)?;
        }
    }
    /// The answer for known arguments. Only the second number of a product
    /// and the base of a power can be 0. `digit` has only one.
    pub(super) fn compute(&mut self, id: u32, op: Op, a: Num, b: Num, stack: &mut Vec<Frame>) -> Result<State> {
        if matches!(op, Op::Mul | Op::Pow) {
            let n = if op == Op::Mul { self.times(a, b)? } else { self.power(a, b)? };
            return Ok(State::Return(self.vm.value(Val::Lit(n))?));
        }
        let parts = self.parts(id, op)?;
        let (q, r) = self.divide(a, if op == Op::Digit { Num::Small(2) } else { b })?;
        let q = self.vm.done(Val::Lit(q))?;
        match parts {
            Parts::Tagged(tags) if op == Op::Digit => {
                stack.push(Frame::Arg(q));
                Ok(State::Return(tags[usize::from(r != ZERO)]))
            }
            Parts::Pair(pack, bits) => {
                let r = match op {
                    Op::Digit => bits[usize::from(r != ZERO)],
                    _ => self.vm.done(Val::Lit(r))?,
                };
                stack.push(Frame::Arg(r));
                stack.push(Frame::Arg(q));
                Ok(State::Return(pack))
            }
            Parts::Tagged(_) => Err(Error::InvalidBlock),
        }
    }
}
