//! Reading words, bits, numbers and propositions into the circuit.
//!
//! Each case ends in a call of a theorem in `lib/std/tactic/bv`, whose type
//! says which wire carries the result.
use super::*;

/// A number that is the value of a word: `proof` shows `e == to_nat(word)`.
#[derive(Clone, Copy)]
pub(super) struct Number { width: u32, word: Local, proof: Local }

/// A bit that says whether a proposition holds.
#[derive(Clone, Copy)]
pub(super) struct Judged {
    pub bit: Local,
    pub reflects: Local,
    /// The width and both sides when the proposition itself is a word equality.
    pub words: Option<[Local; 3]>,
}

fn bits(n: &[u64]) -> u32 { n.last().map_or(0, |top| n.len() as u32 * 64 - top.leading_zeros()) }

fn trailing_zeros(n: &[u64]) -> u32 {
    let i = n.iter().position(|w| *w != 0).unwrap_or(0);
    i as u32 * 64 + n.get(i).map_or(0, |w| w.trailing_zeros())
}

pub(super) fn power(k: u32) -> Vec<u64> {
    let mut n = vec![0; k as usize / 64 + 1];
    n[k as usize / 64] = 1 << (k % 64);
    n
}

impl Front<'_, '_, '_> {
    // Constants.

    /// The value of a number that has one. Only closed terms are computed. An
    /// open one could unfold to all the bits of a word.
    pub(super) fn known_number(&mut self, x: Local) -> Result<Option<Vec<u64>>> {
        let mut x = x;
        for more in 0u64..256 {
            x = if self.el.a.is_closed(x) { self.el.a.whnf(self.el.module, x, self.d)? } else { self.exposed(x)?.1 };
            match self.el.a.get(x) {
                N::Zero => return Ok(Some(if more == 0 { vec![] } else { vec![more] })),
                n @ (N::Lit(_) | N::Big(_)) => {
                    let n = self.el.a.words(n).unwrap();
                    return Ok(Some(k1_arena::nat::add(&n, if more == 0 { &[] } else { std::slice::from_ref(&more) })));
                }
                N::Succ(p) => x = p,
                _ => break,
            }
        }
        Ok(None)
    }

    pub(super) fn known_small(&mut self, x: Local) -> Result<Option<u32>> {
        Ok(match self.known_number(x)?.as_deref() {
            Some([]) => Some(0),
            Some(&[n]) => u32::try_from(n).ok().filter(|n| *n < 1 << 31),
            _ => None,
        })
    }

    fn width(&mut self, n: Local) -> Result<u32> {
        match self.known_number(n)?.as_deref() {
            Some([]) => Ok(0),
            Some(&[n]) if n <= WIDEST.into() => Ok(n as u32),
            Some(n) => Err(err(format!("bv_decide: a word of {} bits is too wide, the limit is {WIDEST}", k1_arena::nat::decimal(n)))),
            None => {
                let n = self.el.format_local(n, self.el.ctx.len());
                Err(err(format!("bv_decide: the width `{n}` isn't a known number")))
            }
        }
    }

    fn known_bit(&mut self, b: Local) -> Result<Option<bool>> {
        Ok(match self.exposed(b)?.0 {
            Some(Op::True) => Some(true),
            Some(Op::False) => Some(false),
            _ => None,
        })
    }

    pub(super) fn exposed(&mut self, x: Local) -> Result<(Option<Op>, Local, Vec<Local>)> {
        let ops = std::mem::take(&mut self.ops);
        let x = self.el.a.expose(self.el.module, x, &|id| ops.contains_key(&id), self.d);
        self.ops = ops;
        let x = self.copy(x?)?;
        let (head, args) = self.el.a.head_args(x);
        let op = match head {
            N::Global(id, _) | N::Rec(id, _) => self.ops.get(&id).copied(),
            _ => None,
        };
        Ok((op, x, args))
    }

    /// The parts of a match on a bit: the bit, then what `true` and `false` give.
    fn choice(&mut self, args: &[Local]) -> Result<Option<[Local; 3]>> {
        let &[motive, no, yes, b] = args else { return Ok(None) };
        let N::Lam(_, body) = self.el.a.get(motive) else { return Ok(None) };
        Ok((!self.el.a.depends_on(body, 0, self.d)?).then_some([b, yes, no]))
    }

    fn select(&mut self, ty: Local, b: Local, yes: Local, no: Local) -> Result<Local> {
        self.call("BvDecide::choose", &[ty, b, yes, no])
    }

    fn word_type(&mut self, n: u32) -> Result<Local> {
        let n = self.small(n)?;
        self.call("BitVec", &[n])
    }

    // Words.

    pub(super) fn word(&mut self, x: Local, n: u32) -> Result<Carried> {
        let x = self.copy(x)?;
        if let Some(&w) = self.words.get(&x) { return Ok(w) }
        let (op, y, args) = self.exposed(x)?;
        let w = match self.words.get(&y) {
            Some(&w) => w,
            None => self.operation(op, y, &args, n)?,
        };
        self.words.insert(x, w);
        self.words.insert(y, w);
        Ok(w)
    }

    fn arbitrary_word(&mut self, x: Local, n: u32) -> Result<Carried> {
        let w = self.new_word(n, x)?;
        self.atoms.push(Atom { term: x, wire: w.wire, width: Some(n) });
        Ok(w)
    }

    /// `x` is carried like `y`, which it equals.
    fn equal_to(&mut self, x: Local, y: Local, n: u32, equal: Local) -> Result<Carried> {
        let y = self.copy(y)?;
        self.rewrites.insert(x, (y, equal));
        let w = self.word(y, n)?;
        let args = [self.value, self.small(n)?, x, y, self.wire(w.wire)?, equal, w.proof];
        Ok(Carried { wire: w.wire, proof: self.call("BvDecide::same_word", &args)? })
    }

    /// Did rewriting one or both sides already prove the whole goal?
    /// Only actual equalities count here. Two terms sharing a wire still
    /// need the proof that the wire carries each of them.
    pub(super) fn rewritten_goal(&mut self, [n, x, y]: [Local; 3]) -> Result<Option<Local>> {
        if x == y {
            let ty = self.call("BitVec", &[n])?;
            return Ok(Some(self.el.a.put(N::Refl(ty, x))?));
        }
        let [left, right] = [x, y].map(|t| self.rewrites.get(&t).copied());
        let (z, p, q) = match (left, right) {
            (Some((z, p)), _) if z == y => return Ok(Some(p)),
            (_, Some((z, q))) if z == x => {
                let ty = self.call("BitVec", &[n])?;
                (x, self.el.a.put(N::Refl(ty, x))?, q)
            }
            (Some((a, p)), Some((b, q))) if a == b => (a, p, q),
            _ => {
                if self.saw_complement && let Some(width) = self.known_small(n)? && width != 0 {
                    return self.same_sum(x, y, width)
                }
                return Ok(None)
            }
        };
        Ok(Some(self.call("BvDecide::common_result", &[n, x, y, z, p, q])?))
    }

    /// The sign bit of a word, read at every position past its end.
    fn signed(&mut self, w: WireId, n: u32) -> WireId {
        let sign = self.circuit.wire(Wire::Spread(n - 1, w));
        self.circuit.wire(Wire::Join(n, w, sign))
    }

    /// The result of an operation whose inputs are on the same wires as those
    /// of an earlier one, maybe in the other order. `f` is the operation, and
    /// `turn` says that it doesn't care about the order.
    fn known_word(&mut self, op: Op, n: u32, f: Local, turn: Option<Local>, a: (Local, Carried), b: (Local, Carried)) -> Result<Option<Carried>> {
        let width = self.small(n)?;
        let mut head = vec![self.value, width, f];
        let (lemma, [x, y], output) = if let Some(s) = self.shared.get(&(op, n, a.1.wire, b.1.wire)) {
            ("BvDecide::again_word", s.inputs, s.output)
        } else if let Some(turn) = turn && let Some(s) = self.shared.get(&(op, n, b.1.wire, a.1.wire)) {
            head.push(turn);
            ("BvDecide::swapped_word", s.inputs, s.output)
        } else { return Ok(None) };
        head.extend([a.0, b.0, x.0, y.0, self.wire(a.1.wire)?, self.wire(b.1.wire)?, self.wire(output.wire)?]);
        head.extend([a.1.proof, b.1.proof, x.1.proof, y.1.proof, output.proof]);
        Ok(Some(Carried { wire: output.wire, proof: self.call(lemma, &head)? }))
    }

    /// The same for two bits.
    fn known_bits(&mut self, op: Op, f: Local, turn: Local, a: (Local, Carried), b: (Local, Carried)) -> Result<Option<Carried>> {
        let mut head = vec![self.value, f];
        let (lemma, [x, y], output) = if let Some(s) = self.shared.get(&(op, 0, a.1.wire, b.1.wire)) {
            ("BvDecide::again_bit", s.inputs, s.output)
        } else if let Some(s) = self.shared.get(&(op, 0, b.1.wire, a.1.wire)) {
            head.push(turn);
            ("BvDecide::swapped_bit", s.inputs, s.output)
        } else { return Ok(None) };
        head.extend([a.0, b.0, x.0, y.0, self.wire(a.1.wire)?, self.wire(b.1.wire)?, self.wire(output.wire)?]);
        head.extend([a.1.proof, b.1.proof, x.1.proof, y.1.proof, output.proof]);
        Ok(Some(Carried { wire: output.wire, proof: self.call(lemma, &head)? }))
    }

    /// The same for a row of carries or agreements.
    fn known_row(&mut self, op: Op, n: u32, row: &'static str, a: (Local, Carried), b: (Local, Carried)) -> Result<Option<Carried>> {
        let Some(&Shared { inputs: [x, y], output }) = self.shared.get(&(op, n, a.1.wire, b.1.wire)) else { return Ok(None) };
        let width = self.small(n)?;
        let args = [self.value, width, self.call(row, &[width])?, a.0, b.0, x.0, y.0, self.wire(a.1.wire)?, self.wire(b.1.wire)?,
            self.wire(output.wire)?, a.1.proof, b.1.proof, x.1.proof, y.1.proof, output.proof];
        Ok(Some(Carried { wire: output.wire, proof: self.call("BvDecide::again_row", &args)? }))
    }

    fn share(&mut self, op: Op, n: u32, a: (Local, Carried), b: (Local, Carried), output: Carried) {
        self.shared.insert((op, n, a.1.wire, b.1.wire), Shared { inputs: [a, b], output });
    }

    /// Shift once after a bitwise operation on two words shifted the same way.
    /// The copied terms share nodes, so the two comparisons check the count
    /// and the shift (including its width). Fixed shifts already cost no gates.
    fn common_shift(&mut self, width: Local, word: Local, f: Local, a: Local, b: Local) -> Result<Option<(Local, Local)>> {
        let (N::App(left, k), N::App(right, j)) = (self.el.a.get(a), self.el.a.get(b)) else { return Ok(None) };
        if k != j { return Ok(None) }
        let (N::App(shift, x), N::App(other, y)) = (self.el.a.get(left), self.el.a.get(right)) else { return Ok(None) };
        if shift != other { return Ok(None) }
        let N::App(head, _) = self.el.a.get(shift) else { return Ok(None) };
        let N::Global(id, _) = self.el.a.get(head) else { return Ok(None) };
        let lemma = match self.ops.get(&id) {
            Some(Op::ShiftLeft) => "BvDecide::zip_left",
            Some(Op::ShiftRight) => "BvDecide::zip_right",
            Some(Op::SignedShift) => "BvDecide::zip_signed",
            _ => return Ok(None),
        };
        // With an unreadable count the two shifts may be atoms in hypotheses.
        if self.known_small(k)?.is_some() || self.numeral(k)?.is_none() { return Ok(None) }
        let zipped = self.el.a.apply(word, &[x, y])?;
        let out = self.el.a.apply(shift, &[zipped, k])?;
        let no = self.bool(false)?;
        let pad = self.el.a.put(N::Refl(self.bool_type, no))?;
        let equal = self.call(lemma, &[width, f, pad, x, y, k])?;
        Ok(Some((out, equal)))
    }

    fn operation(&mut self, op: Option<Op>, x: Local, args: &[Local], n: u32) -> Result<Carried> {
        let v = self.value;
        if n == 0 { return Ok(Carried { wire: self.nothing(), proof: self.call("BvDecide::no_width", &[v, x])? }) }
        let width = self.small(n)?;
        if let (Some(op @ (Op::Add | Op::Sub)), &[_, a, b]) = (op, args)
            && let Some((y, equal)) = self.cancel(op, width, a, b)?
        {
            return self.equal_to(x, y, n, equal);
        }
        if matches!(op, Some(Op::Add | Op::Sub | Op::Mul)) && let Some((y, equal)) = self.normal_sum(x, n)? {
            return self.equal_to(x, y, n, equal);
        }
        Ok(match (op, args) {
            (Some(op @ (Op::Band | Op::Bor | Op::Bxor)), &[_, a, b]) => {
                let (kind, f, word, turn) = match op {
                    Op::Band => (Kind::And, "Bool::and", "BitVec::band", "BvDecide::turn_and"),
                    Op::Bor => (Kind::Or, "Bool::or", "BitVec::bor", "BvDecide::turn_or"),
                    _ => (Kind::Xor, "Bool::xor", "BitVec::bxor", "BvDecide::turn_xor"),
                };
                let (f, word, turn) = (self.global(f)?, self.call(word, &[width])?, self.global(turn)?);
                if let Some((y, equal)) = self.common_shift(width, word, f, a, b)? {
                    return self.equal_to(x, y, n, equal);
                }
                let (wa, wb) = (self.word(a, n)?, self.word(b, n)?);
                let turn = self.call("BvDecide::turn_zip", &[width, f, turn])?;
                if let Some(z) = self.known_word(op, n, word, Some(turn), (a, wa), (b, wb))? { return Ok(z) }
                let z = self.new_word(n, x)?;
                self.share(op, n, (a, wa), (b, wb), z);
                let args = [v, width, f, a, b, self.wire(wa.wire)?, self.wire(wb.wire)?, self.wire(z.wire)?, wa.proof, wb.proof, z.proof];
                let proof = self.call("BvDecide::zip_line", &args)?;
                self.line(kind, n, &[wa.wire, wb.wire, z.wire], proof)?;
                z
            }
            (Some(Op::Complement), &[_, a]) => {
                self.saw_complement = true;
                let w = self.word(a, n)?;
                let args = [v, width, a, self.wire(w.wire)?, w.proof];
                Carried { wire: self.circuit.wire(Wire::Inverted(w.wire)), proof: self.call("BvDecide::complement_is", &args)? }
            }
            (Some(Op::Zero), _) => Carried { wire: self.nothing(), proof: self.call("BvDecide::zero_is", &[v, width])? },
            (Some(Op::AllOnes), _) => {
                let none = self.nothing();
                Carried { wire: self.circuit.wire(Wire::Inverted(none)), proof: self.call("BvDecide::all_ones_is", &[v, width])? }
            }
            (Some(op @ (Op::Add | Op::Sub)), &[_, a, b]) => {
                let (wa, wb) = (self.word(a, n)?, self.word(b, n)?);
                let word = self.call(if op == Op::Add { "BitVec::add" } else { "BitVec::sub" }, &[width])?;
                let turn = if op == Op::Add { Some(self.call("BvDecide::turn_add", &[width])?) } else { None };
                if let Some(z) = self.known_word(op, n, word, turn, (a, wa), (b, wb))? { return Ok(z) }
                let c = self.chain(op == Op::Sub, a, b, n)?;
                let z = self.new_word(n, x)?;
                self.share(op, n, (a, wa), (b, wb), z);
                let args = [v, width, a, b, self.wire(wa.wire)?, self.wire(wb.wire)?, self.wire(c.wire)?, self.wire(z.wire)?,
                    wa.proof, wb.proof, c.proof, z.proof];
                let proof = self.call(if op == Op::Add { "BvDecide::add_line" } else { "BvDecide::sub_line" }, &args)?;
                self.line(Kind::Sums, n, &[wa.wire, wb.wire, c.wire, z.wire], proof)?;
                z
            }
            (Some(Op::Mul), &[_, a, b]) => {
                if let Some(c) = self.fixed_word(a, n)? {
                    let b = self.call("BitVec::to_nat", &[width, b])?;
                    return self.word_times(x, c, b, n);
                }
                // Not taken apart, but the order doesn't matter.
                let [a, b] = [self.copy(a)?, self.copy(b)?];
                let next = self.parts.len() as u32;
                let i = self.parts.entry(a).or_insert((next, a)).0;
                let next = self.parts.len() as u32;
                let j = self.parts.entry(b).or_insert((next, b)).0;
                if i <= j { return self.arbitrary_word(x, n) }
                let y = self.call("BitVec::mul", &[width, b, a])?;
                let equal = self.call("BvDecide::turn_mul", &[width, a, b])?;
                self.equal_to(x, y, n, equal)?
            }
            (Some(Op::OfNat), &[_, e]) => self.of_number(x, e, n)?,
            (Some(Op::Resize), &[m, a, _]) => {
                let from = self.width(m)?;
                if from == n {
                    let equal = self.call("BvDecide::wide_same", &[width, a])?;
                    return self.equal_to(x, a, n, equal);
                }
                let w = self.word(a, from)?;
                let args = [v, m, a, self.wire(w.wire)?, w.proof, width];
                let none = self.nothing();
                Carried { wire: self.circuit.wire(Wire::Join(from, w.wire, none)), proof: self.call("BvDecide::resize_is", &args)? }
            }
            (Some(Op::SignExtend), &[m, a, _]) => {
                let from = self.width(m)?;
                if from == 0 { return self.arbitrary_word(x, n) }
                let w = self.word(a, from)?;
                let args = [v, m, a, self.wire(w.wire)?, w.proof, self.checked()?, width];
                Carried { wire: self.signed(w.wire, from), proof: self.call("BvDecide::sign_extend_is", &args)? }
            }
            (Some(op @ (Op::ShiftLeft | Op::ShiftRight | Op::SignedShift)), &[_, a, count]) => {
                let Some(k) = self.known_small(count)? else { return self.shift_by_number(op, x, a, count, n) };
                let w = self.word(a, n)?;
                let k_term = self.small(k)?;
                match op {
                    Op::ShiftLeft => {
                        let args = [v, width, a, self.wire(w.wire)?, w.proof, k_term];
                        let none = self.nothing();
                        Carried { wire: self.circuit.wire(Wire::Join(k, none, w.wire)), proof: self.call("BvDecide::shift_left_is", &args)? }
                    }
                    Op::ShiftRight => {
                        let args = [v, width, a, self.wire(w.wire)?, w.proof, k_term];
                        let none = self.nothing();
                        let rest = self.circuit.wire(Wire::Skip(k, w.wire));
                        Carried { wire: self.circuit.wire(Wire::Join(n.saturating_sub(k), rest, none)), proof: self.call("BvDecide::shift_right_is", &args)? }
                    }
                    _ => {
                        let args = [v, width, a, self.wire(w.wire)?, w.proof, self.checked()?, k_term];
                        let all = self.signed(w.wire, n);
                        Carried { wire: self.circuit.wire(Wire::Skip(k, all)), proof: self.call("BvDecide::signed_shift_is", &args)? }
                    }
                }
            }
            (Some(Op::Concat), &[p, q, lo, hi]) => {
                let (np, nq) = (self.width(p)?, self.width(q)?);
                let (wl, wh) = (self.word(lo, np)?, self.word(hi, nq)?);
                let args = [v, p, q, lo, hi, self.wire(wl.wire)?, self.wire(wh.wire)?, wl.proof, wh.proof];
                Carried { wire: self.circuit.wire(Wire::Join(np, wl.wire, wh.wire)), proof: self.call("BvDecide::concat_is", &args)? }
            }
            (Some(op @ (Op::TakeLow | Op::DropLow)), &[p, q, a]) => {
                let (np, nq) = (self.width(p)?, self.width(q)?);
                let w = self.word(a, np + nq)?;
                let args = [v, p, q, a, self.wire(w.wire)?, w.proof];
                if op == Op::TakeLow { Carried { wire: w.wire, proof: self.call("BvDecide::take_low_is", &args)? } }
                else { Carried { wire: self.circuit.wire(Wire::Skip(np, w.wire)), proof: self.call("BvDecide::drop_low_is", &args)? } }
            }
            (Some(Op::Repeat), &[_, b]) => {
                let w = self.bit(b)?;
                let args = [v, width, b, self.wire(w.wire)?, w.proof];
                Carried { wire: self.circuit.wire(Wire::Spread(0, w.wire)), proof: self.call("BvDecide::repeat_is", &args)? }
            }
            (Some(Op::Cons), &[k, b, rest]) => {
                let (wb, w) = (self.bit(b)?, self.word(rest, n - 1)?);
                let args = [v, k, b, rest, self.wire(wb.wire)?, self.wire(w.wire)?, wb.proof, w.proof];
                Carried { wire: self.circuit.wire(Wire::Join(1, wb.wire, w.wire)), proof: self.call("BvDecide::cons_is", &args)? }
            }
            (Some(Op::Cases), args) if let Some([b, yes, no]) = self.choice(args)? => {
                let (wb, wy, wn) = (self.bit(b)?, self.word(yes, n)?, self.word(no, n)?);
                let z = self.new_word(n, x)?;
                let args = [v, width, b, yes, no, self.wire(wb.wire)?, self.wire(wy.wire)?, self.wire(wn.wire)?, self.wire(z.wire)?,
                    wb.proof, wy.proof, wn.proof, z.proof];
                let proof = self.call("BvDecide::choice_line", &args)?;
                let all = self.circuit.wire(Wire::Spread(0, wb.wire));
                self.line(Kind::Picks, n, &[all, wy.wire, wn.wire, z.wire], proof)?;
                z
            }
            _ => self.arbitrary_word(x, n)?,
        })
    }

    /// The word of the lowest `n` bits of a number.
    fn of_number(&mut self, x: Local, e: Local, n: u32) -> Result<Carried> {
        let v = self.value;
        let width = self.small(n)?;
        if let Some(c) = self.known_number(e)? {
            let args = [v, width, self.number(c.clone())?];
            let proof = self.call("BvDecide::number_is", &args)?;
            return Ok(Carried { wire: self.circuit.wire(Wire::Num(n, c)), proof });
        }
        // Sums and products can be taken apart at this width. The bits beyond
        // it don't matter.
        let (op, e, args) = self.exposed(e)?;
        let sum = match (op, &args[..]) {
            (Some(Op::Plus), &[a, b]) => Some([a, b]),
            _ => self.successors(e)?,
        };
        if let Some([a, b]) = sum {
            let [wa, wb] = [self.call("BitVec::of_nat", &[width, a])?, self.call("BitVec::of_nat", &[width, b])?];
            let y = self.call("BitVec::add", &[width, wa, wb])?;
            let equal = self.call("BvDecide::word_of_sum", &[width, a, b])?;
            return self.equal_to(x, y, n, equal);
        }
        if op == Some(Op::Times) && let &[a, b] = &args[..] {
            if let Some(c) = self.known_number(a)? { return self.word_times(x, c, b, n) }
            if let Some(c) = self.known_number(b)? {
                let c_term = self.number(c.clone())?;
                let turned = self.call("BvDecide::multiplied", &[c_term, a])?;
                let y = self.call("BitVec::of_nat", &[width, turned])?;
                let equal = self.call("BvDecide::times_flipped", &[a, c_term])?;
                let equal = self.call("BvDecide::word_of_same", &[width, e, turned, equal])?;
                let w = self.word_times(y, c, a, n)?;
                let args = [v, width, x, y, self.wire(w.wire)?, equal, w.proof];
                return Ok(Carried { wire: w.wire, proof: self.call("BvDecide::same_word", &args)? });
            }
        }
        let Some(m) = self.numeral(e)? else { return self.arbitrary_word(x, n) };
        let from = self.small(m.width)?;
        let y = self.call("BvDecide::wide", &[from, width, m.word])?;
        let equal = self.call("BvDecide::word_of_number", &[from, width, e, m.word, m.proof])?;
        self.equal_to(x, y, n, equal)
    }

    /// `x` is the word of `c * e`.
    fn word_times(&mut self, x: Local, c: Vec<u64>, e: Local, n: u32) -> Result<Carried> {
        let width = self.small(n)?;
        if c.is_empty() { return self.of_number(x, self.zero, n) }
        if c == [1] {
            let y = self.call("BitVec::of_nat", &[width, e])?;
            let one = self.small(1)?;
            let e1 = self.call("BvDecide::multiplied", &[one, e])?;
            let equal = self.call("BvDecide::times_one", &[e])?;
            let equal = self.call("BvDecide::word_of_same", &[width, e1, e, equal])?;
            return self.equal_to(x, y, n, equal);
        }
        let k = trailing_zeros(&c);
        if k > 0 {
            let odd = k1_arena::nat::divide(&c, &power(k)).unwrap().0;
            let (k, c, odd) = (self.small(k)?, self.number(c)?, self.number(odd)?);
            let less = self.call("BvDecide::multiplied", &[odd, e])?;
            let limit = self.call("BvDecide::limit", &[k])?;
            let [whole, split] = [self.call("BvDecide::multiplied", &[c, e])?, self.call("BvDecide::multiplied", &[limit, less])?];
            let equal = self.call("BvDecide::times_power", &[k, odd, e])?;
            let equal = self.call("BvDecide::word_of_same", &[width, whole, split, equal])?;
            let [part, middle] = [self.call("BitVec::of_nat", &[width, less])?, self.call("BitVec::of_nat", &[width, split])?];
            let y = self.call("BitVec::shift_left", &[width, part, k])?;
            let shifted = self.call("BvDecide::word_of_product", &[width, k, less])?;
            let ty = self.word_type(n)?;
            let equal = self.call("BvDecide::through", &[ty, x, middle, y, equal, shifted])?;
            return self.equal_to(x, y, n, equal);
        }
        let less = self.number(k1_arena::nat::sub(&c, &[1]).unwrap())?;
        let rest = self.call("BvDecide::multiplied", &[less, e])?;
        let [a, b] = [self.call("BitVec::of_nat", &[width, e])?, self.call("BitVec::of_nat", &[width, rest])?];
        let y = self.call("BitVec::add", &[width, a, b])?;
        let equal = self.call("BvDecide::word_of_sum", &[width, e, rest])?;
        self.equal_to(x, y, n, equal)
    }

    /// The carries of `a + b`, or the borrows of `a - b`.
    fn chain(&mut self, borrow: bool, a: Local, b: Local, n: u32) -> Result<Carried> {
        let (wa, wb) = (self.word(a, n)?, self.word(b, n)?);
        let v = self.value;
        let width = self.small(n)?;
        let f = self.call(if borrow { "BvDecide::not_bit" } else { "BvDecide::bit" }, &[width, a])?;
        let g = self.call("BvDecide::bit", &[width, b])?;
        let no = self.bool(false)?;
        let row = self.call("BvDecide::carry_at", &[f, g, no])?;
        let row = self.copy(row)?;
        if let Some(&c) = self.words.get(&row) { return Ok(c) }
        let (op, name) = if borrow { (Op::BorrowOut, "BvDecide::borrow_row") } else { (Op::CarryOut, "BvDecide::carry_row") };
        if let Some(c) = self.known_row(op, n, name, (a, wa), (b, wb))? { return Ok(c) }
        let c = self.family(n + 1, row, "BvDecide::carries_are", &[f, g])?;
        self.share(op, n, (a, wa), (b, wb), c);
        let (first, read) = if borrow {
            let args = [v, width, a, self.wire(wa.wire)?, wa.proof];
            (self.circuit.wire(Wire::Inverted(wa.wire)), self.call("BvDecide::inverted_is", &args)?)
        } else { (wa.wire, wa.proof) };
        let wire = self.wire(c.wire)?;
        let proof = self.call("BvDecide::carry_start", &[v, f, g, wire, c.proof])?;
        let start = self.circuit.wire(Wire::Inverted(c.wire));
        self.line(Kind::IsTrue, 1, &[start], proof)?;
        let args = [v, width, f, g, self.wire(first)?, self.wire(wb.wire)?, wire, read, wb.proof, c.proof];
        let proof = self.call("BvDecide::carry_line", &args)?;
        let next = self.circuit.wire(Wire::Skip(1, c.wire));
        self.line(Kind::Carries, n, &[first, wb.wire, c.wire, next], proof)?;
        self.words.insert(row, c);
        Ok(c)
    }

    /// Whether two words agree below each position.
    fn agreement(&mut self, a: Local, b: Local, n: u32) -> Result<Carried> {
        let (wa, wb) = (self.word(a, n)?, self.word(b, n)?);
        let v = self.value;
        let width = self.small(n)?;
        let f = self.call("BvDecide::bit", &[width, a])?;
        let g = self.call("BvDecide::bit", &[width, b])?;
        let row = self.call("BvDecide::agree_at", &[f, g])?;
        let row = self.copy(row)?;
        if let Some(&c) = self.words.get(&row) { return Ok(c) }
        if let Some(c) = self.known_row(Op::EqBit, n, "BvDecide::agree_row", (a, wa), (b, wb))? { return Ok(c) }
        let c = self.family(n + 1, row, "BvDecide::agreement_is", &[f, g])?;
        self.share(Op::EqBit, n, (a, wa), (b, wb), c);
        let wire = self.wire(c.wire)?;
        let proof = self.call("BvDecide::agree_start", &[v, f, g, wire, c.proof])?;
        self.line(Kind::IsTrue, 1, &[c.wire], proof)?;
        let args = [v, width, a, b, self.wire(wa.wire)?, self.wire(wb.wire)?, wire, wa.proof, wb.proof, c.proof];
        let proof = self.call("BvDecide::agree_line", &args)?;
        let next = self.circuit.wire(Wire::Skip(1, c.wire));
        self.line(Kind::Agrees, n, &[wa.wire, wb.wire, c.wire, next], proof)?;
        self.words.insert(row, c);
        Ok(c)
    }

    /// A shift by an amount that isn't known: one choice for each of its bits.
    /// See `barrel.hthr`.
    fn shift_by_number(&mut self, op: Op, x: Local, a: Local, count: Local, n: u32) -> Result<Carried> {
        let Some(count_word) = self.numeral(count)? else { return self.arbitrary_word(x, n) };
        let (step, far, shift) = match op {
            Op::ShiftLeft => ("BvDecide::left_step", "BvDecide::left_far", "BitVec::shift_left"),
            Op::ShiftRight => ("BvDecide::right_step", "BvDecide::right_far", "BitVec::shift_right"),
            _ => ("BvDecide::signed_step", "BvDecide::signed_far", "BitVec::arithmetic_shift_right"),
        };
        let width = self.small(n)?;
        let step = self.call(step, &[width])?;
        // 2^useful is at least the width, so more bits only say that nothing is left.
        let useful = n.next_power_of_two().trailing_zeros();
        let given = self.small(count_word.width)?;
        let used = count_word.width.min(useful);
        let m = self.small(used)?;
        let amount = if used == count_word.width { count_word.word } else { self.call("BvDecide::wide", &[given, m, count_word.word])? };
        let ty = self.word_type(n)?;
        let mut y = a;
        let mut proof = self.call("BvDecide::no_stage", &[width, m, step, a, amount])?;
        for j in 0..used {
            let at = self.small(j)?;
            let b = self.call("BitVec::bit_at", &[m, amount, at])?;
            let far = self.small(1 << j)?;
            let moved = self.call(shift, &[width, y, far])?;
            proof = self.call("BvDecide::stage", &[width, m, step, a, y, amount, at, proof])?;
            y = self.select(ty, b, moved, y)?;
        }
        if used == count_word.width {
            let equal = self.call("BvDecide::all_stages", &[width, m, step, a, y, amount, count, count_word.proof, proof])?;
            return self.equal_to(x, y, n, equal);
        }
        let fits = self.checked()?;
        let settles = self.call(far, &[width, m, fits])?;
        let args = [width, given, m, step, a, y, count_word.word, count, count_word.proof, settles, proof];
        let equal = self.call("BvDecide::far_or_near", &args)?;
        let next = self.el.a.put(N::Succ(count))?;
        let limit = self.number(power(used))?;
        let near = self.call("BvDecide::at_most_number_bit", &[next, limit])?;
        let gone = self.call(shift, &[width, a, limit])?;
        let y = self.select(ty, near, y, gone)?;
        self.equal_to(x, y, n, equal)
    }

    // Bits.

    pub(super) fn bit(&mut self, b: Local) -> Result<Carried> {
        let b = self.copy(b)?;
        if let Some(&w) = self.bits.get(&b) { return Ok(w) }
        let (op, y, args) = self.exposed(b)?;
        let w = match self.bits.get(&y) {
            Some(&w) => w,
            None => self.bit_operation(op, y, &args)?,
        };
        self.bits.insert(b, w);
        self.bits.insert(y, w);
        Ok(w)
    }

    fn arbitrary_bit(&mut self, x: Local) -> Result<Carried> {
        let w = self.new_bit(x)?;
        self.atoms.push(Atom { term: x, wire: w.wire, width: None });
        Ok(w)
    }

    fn equal_to_bit(&mut self, x: Local, y: Local, equal: Local) -> Result<Carried> {
        let w = self.bit(y)?;
        let args = [self.value, x, y, self.wire(w.wire)?, equal, w.proof];
        Ok(Carried { wire: w.wire, proof: self.call("BvDecide::same_bit", &args)? })
    }

    fn bit_operation(&mut self, op: Option<Op>, x: Local, args: &[Local]) -> Result<Carried> {
        let v = self.value;
        Ok(match (op, args) {
            (Some(Op::True), _) => Carried { wire: self.circuit.number(1, 1), proof: self.call("BvDecide::true_is", &[v])? },
            (Some(Op::False), _) => Carried { wire: self.nothing(), proof: self.call("BvDecide::false_is", &[v])? },
            (Some(Op::Not), &[a]) => {
                let w = self.bit(a)?;
                let args = [v, a, self.wire(w.wire)?, w.proof];
                Carried { wire: self.circuit.wire(Wire::Inverted(w.wire)), proof: self.call("BvDecide::not_is", &args)? }
            }
            (Some(op @ (Op::And | Op::Or | Op::Xor)), &[a, b]) => {
                let (wa, wb) = (self.bit(a)?, self.bit(b)?);
                let (kind, f, turn) = match op {
                    Op::And => (Kind::And, "Bool::and", "BvDecide::turn_and"),
                    Op::Or => (Kind::Or, "Bool::or", "BvDecide::turn_or"),
                    _ => (Kind::Xor, "Bool::xor", "BvDecide::turn_xor"),
                };
                let (f, turn) = (self.global(f)?, self.global(turn)?);
                if let Some(z) = self.known_bits(op, f, turn, (a, wa), (b, wb))? { return Ok(z) }
                let z = self.new_bit(x)?;
                self.share(op, 0, (a, wa), (b, wb), z);
                let args = [v, f, a, b, self.wire(wa.wire)?, self.wire(wb.wire)?, self.wire(z.wire)?, wa.proof, wb.proof, z.proof];
                let proof = self.call("BvDecide::bool_line", &args)?;
                self.line(kind, 1, &[wa.wire, wb.wire, z.wire], proof)?;
                z
            }
            (Some(Op::Cases), args) if let Some([b, yes, no]) = self.choice(args)? => {
                let (wb, wy, wn) = (self.bit(b)?, self.bit(yes)?, self.bit(no)?);
                let z = self.new_bit(x)?;
                let args = [v, b, yes, no, self.wire(wb.wire)?, self.wire(wy.wire)?, self.wire(wn.wire)?, self.wire(z.wire)?,
                    wb.proof, wy.proof, wn.proof, z.proof];
                let proof = self.call("BvDecide::bit_choice_line", &args)?;
                self.line(Kind::Picks, 1, &[wb.wire, wy.wire, wn.wire, z.wire], proof)?;
                z
            }
            (Some(Op::BitAt), &[m, a, k]) => {
                let n = self.width(m)?;
                match self.known_small(k)? {
                    Some(k) if k < n => {
                        let w = self.word(a, n)?;
                        let args = [v, m, a, self.wire(w.wire)?, w.proof, self.small(k)?, self.checked()?];
                        Carried { wire: self.circuit.wire(Wire::Spread(k, w.wire)), proof: self.call("BvDecide::bit_is", &args)? }
                    }
                    Some(k) => {
                        let args = [v, m, a, self.small(k)?, self.checked()?];
                        Carried { wire: self.nothing(), proof: self.call("BvDecide::outside_is", &args)? }
                    }
                    None if n == 0 || self.numeral(k)?.is_none() => self.arbitrary_bit(x)?,
                    None => {
                        let moved = self.call("BitVec::shift_right", &[m, a, k])?;
                        let zero = self.small(0)?;
                        let y = self.call("BitVec::bit_at", &[m, moved, zero])?;
                        let equal = self.call("BvDecide::bit_by_shift", &[m, a, k])?;
                        self.equal_to_bit(x, y, equal)?
                    }
                }
            }
            (Some(Op::EqBit), &[m, a, b]) => {
                let n = self.width(m)?;
                let (wa, wb) = (self.word(a, n)?, self.word(b, n)?);
                if wa.wire == wb.wire {
                    let args = [v, m, a, b, self.wire(wa.wire)?, wa.proof, wb.proof];
                    return Ok(Carried { wire: self.circuit.number(1, 1), proof: self.call("BvDecide::wires_agree", &args)? });
                }
                let c = self.agreement(a, b, n)?;
                let args = [v, m, a, b, self.wire(c.wire)?, c.proof];
                Carried { wire: self.circuit.wire(Wire::Spread(n, c.wire)), proof: self.call("BvDecide::equal_is", &args)? }
            }
            (Some(op @ (Op::LessBit | Op::BorrowOut)), &[m, a, b, ref carry @ ..])
                if carry.is_empty() || self.known_bit(carry[0])? == Some(false) =>
            {
                let n = self.width(m)?;
                let c = self.chain(true, a, b, n)?;
                let args = [v, m, a, b, self.wire(c.wire)?, c.proof];
                let lemma = if op == Op::LessBit { "BvDecide::less_is" } else { "BvDecide::borrow_out_is" };
                Carried { wire: self.circuit.wire(Wire::Spread(n, c.wire)), proof: self.call(lemma, &args)? }
            }
            (Some(Op::CarryOut), &[m, a, b, carry]) if self.known_bit(carry)? == Some(false) => {
                let n = self.width(m)?;
                let c = self.chain(false, a, b, n)?;
                let args = [v, m, a, b, self.wire(c.wire)?, c.proof];
                Carried { wire: self.circuit.wire(Wire::Spread(n, c.wire)), proof: self.call("BvDecide::carry_out_is", &args)? }
            }
            (Some(Op::AtMostBit), &[m, a, b]) => {
                let n = self.width(m)?;
                let c = self.chain(true, b, a, n)?;
                let args = [v, m, a, b, self.wire(c.wire)?, c.proof];
                let less = self.circuit.wire(Wire::Spread(n, c.wire));
                Carried { wire: self.circuit.wire(Wire::Inverted(less)), proof: self.call("BvDecide::at_most_is", &args)? }
            }
            (Some(Op::SignedLessBit), &[m, a, b]) if self.width(m)? > 0 => {
                let n = self.width(m)?;
                let last = self.small(n - 1)?;
                let less = self.call("BitVec::unsigned_lt_bit", &[m, a, b])?;
                let [sa, sb] = [self.call("BitVec::bit_at", &[m, a, last])?, self.call("BitVec::bit_at", &[m, b, last])?];
                let signs = self.call("Bool::xor", &[sa, sb])?;
                let y = self.call("Bool::xor", &[less, signs])?;
                let args = [m, a, b, self.checked()?];
                let equal = self.call("BvDecide::signed_less", &args)?;
                self.equal_to_bit(x, y, equal)?
            }
            (Some(op @ (Op::NumberAtMost | Op::NumberSame)), &[a, b]) => {
                // `a < b` is `a + 1 <= b`.
                let (_, a, _) = self.exposed(a)?;
                let less = match self.el.a.get(a) {
                    N::Succ(p) if op == Op::NumberAtMost => Some(p),
                    _ => None,
                };
                let a = less.unwrap_or(a);
                let (Some(na), Some(nb)) = (self.numeral(a)?, self.numeral(b)?) else { return self.arbitrary_bit(x) };
                let m = na.width.max(nb.width);
                let (na, nb) = (self.widen(na, a, m)?, self.widen(nb, b, m)?);
                let (bit, lemma) = match (op, less) {
                    (Op::NumberSame, _) => ("BitVec::eq_bit", "BvDecide::same_number"),
                    (_, Some(_)) => ("BitVec::unsigned_lt_bit", "BvDecide::less_number"),
                    _ => ("BitVec::unsigned_le_bit", "BvDecide::at_most_number"),
                };
                let m = self.small(m)?;
                let y = self.call(bit, &[m, na.word, nb.word])?;
                let equal = self.call(lemma, &[m, a, b, na.word, nb.word, na.proof, nb.proof])?;
                self.equal_to_bit(x, y, equal)?
            }
            _ => self.arbitrary_bit(x)?,
        })
    }

    // Numbers.

    /// `Succ(Succ(p))` as `2 + p`.
    fn successors(&mut self, e: Local) -> Result<Option<[Local; 2]>> {
        let (mut p, mut k) = (e, 0);
        while let N::Succ(q) = self.el.a.get(p) { (p, k) = (q, k + 1) }
        Ok(if k == 0 { None } else { Some([self.small(k)?, p]) })
    }

    fn widen(&mut self, n: Number, e: Local, m: u32) -> Result<Number> {
        if n.width == m { return Ok(n) }
        let [from, to] = [self.small(n.width)?, self.small(m)?];
        let word = self.call("BvDecide::wide", &[from, to, n.word])?;
        let args = [from, to, e, n.word, n.proof, self.checked()?];
        Ok(Number { width: m, word, proof: self.call("BvDecide::wide_number", &args)? })
    }

    /// A number as the value of a word that is wide enough to hold it.
    fn numeral(&mut self, e: Local) -> Result<Option<Number>> {
        let e = self.copy(e)?;
        if let Some(&n) = self.numbers.get(&e) { return Ok(n) }
        let n = self.numeral_of(e)?;
        let n = n.filter(|n| n.width <= WIDEST);
        self.numbers.insert(e, n);
        Ok(n)
    }

    fn numeral_of(&mut self, e: Local) -> Result<Option<Number>> {
        if let Some(c) = self.known_number(e)? {
            let width = bits(&c);
            if width > WIDEST { return Ok(None) }
            let args = [self.small(width)?, self.number(c)?, self.checked()?];
            let word = self.call("BitVec::of_nat", &args[..2])?;
            return Ok(Some(Number { width, word, proof: self.call("BvDecide::fixed_number", &args)? }));
        }
        let (op, e, args) = self.exposed(e)?;
        if op.is_none() && let Some([a, b]) = self.successors(e)? { return self.sum(a, b) }
        Ok(match (op, &args[..]) {
            (Some(Op::ToNat), &[m, x]) => {
                let width = self.width(m)?;
                Some(Number { width, word: x, proof: self.call("BvDecide::word_value", &[m, x])? })
            }
            (Some(Op::Plus), &[a, b]) => return self.sum(a, b),
            (Some(Op::Times), &[a, b]) => {
                if let Some(c) = self.known_number(a)? { return self.times(c, b) }
                let Some(c) = self.known_number(b)? else { return Ok(None) };
                let Some(n) = self.times(c.clone(), a)? else { return Ok(None) };
                let c = self.number(c)?;
                let turned = self.call("BvDecide::multiplied", &[c, a])?;
                let equal = self.call("BvDecide::times_flipped", &[a, c])?;
                Some(self.renamed(n, e, turned, equal)?)
            }
            (Some(Op::Minus), &[a, b]) => {
                let (Some(na), Some(nb)) = (self.numeral(a)?, self.numeral(b)?) else { return Ok(None) };
                let m = na.width.max(nb.width);
                let (na, nb) = (self.widen(na, a, m)?, self.widen(nb, b, m)?);
                let width = self.small(m)?;
                let less = self.call("BitVec::unsigned_lt_bit", &[width, na.word, nb.word])?;
                let [zero, rest] = [self.call("BitVec::zero", &[width])?, self.call("BitVec::sub", &[width, na.word, nb.word])?];
                let ty = self.word_type(m)?;
                let word = self.select(ty, less, zero, rest)?;
                Some(Number { width: m, word, proof: self.call("BvDecide::difference_number", &[width, a, b, na.word, nb.word, na.proof, nb.proof])? })
            }
            (Some(op @ (Op::Over | Op::Rest)), &[a, d]) => {
                let Some(d) = self.known_number(d)? else { return Ok(None) };
                let k = trailing_zeros(&d);
                if d.is_empty() || k > WIDEST || d != power(k) { return Ok(None) }
                let Some(n) = self.numeral(a)? else { return Ok(None) };
                let (from, k_term) = (self.small(n.width)?, self.small(k)?);
                let args = [from, k_term, a, n.word, n.proof];
                Some(if op == Op::Over {
                    let word = self.call("BitVec::shift_right", &[from, n.word, k_term])?;
                    Number { width: n.width, word, proof: self.call("BvDecide::quotient_number", &args)? }
                } else {
                    let word = self.call("BvDecide::wide", &[from, k_term, n.word])?;
                    Number { width: k, word, proof: self.call("BvDecide::remainder_number", &args)? }
                })
            }
            (Some(Op::Cases), args) => {
                let Some([b, yes, no]) = self.choice(args)? else { return Ok(None) };
                let (Some(ny), Some(nn)) = (self.numeral(yes)?, self.numeral(no)?) else { return Ok(None) };
                let m = ny.width.max(nn.width);
                let (ny, nn) = (self.widen(ny, yes, m)?, self.widen(nn, no, m)?);
                let ty = self.word_type(m)?;
                let word = self.select(ty, b, ny.word, nn.word)?;
                let args = [self.small(m)?, b, yes, no, ny.word, nn.word, ny.proof, nn.proof];
                Some(Number { width: m, word, proof: self.call("BvDecide::choice_number", &args)? })
            }
            _ => None,
        })
    }

    /// The number `e`, which equals `from`.
    fn renamed(&mut self, n: Number, e: Local, from: Local, equal: Local) -> Result<Number> {
        let width = self.small(n.width)?;
        let value = self.call("BitVec::to_nat", &[width, n.word])?;
        Ok(Number { proof: self.call("BvDecide::same_value", &[e, from, value, equal, n.proof])?, ..n })
    }

    fn sum(&mut self, a: Local, b: Local) -> Result<Option<Number>> {
        let (Some(na), Some(nb)) = (self.numeral(a)?, self.numeral(b)?) else { return Ok(None) };
        let m = na.width.max(nb.width) + 1;
        let [to, from_a, from_b] = [self.small(m)?, self.small(na.width)?, self.small(nb.width)?];
        let [x, y] = [self.call("BvDecide::wide", &[from_a, to, na.word])?, self.call("BvDecide::wide", &[from_b, to, nb.word])?];
        let word = self.call("BitVec::add", &[to, x, y])?;
        let ok = self.checked()?;
        let args = [to, from_a, from_b, a, b, na.word, nb.word, na.proof, nb.proof, ok, ok];
        Ok(Some(Number { width: m, word, proof: self.call("BvDecide::sum_number", &args)? }))
    }

    /// The number `c * e`.
    fn times(&mut self, c: Vec<u64>, e: Local) -> Result<Option<Number>> {
        if c.is_empty() { return self.numeral(self.zero) }
        let c_term = self.number(c.clone())?;
        let whole = self.call("BvDecide::multiplied", &[c_term, e])?;
        if c == [1] {
            let Some(n) = self.numeral(e)? else { return Ok(None) };
            let equal = self.call("BvDecide::times_one", &[e])?;
            return Ok(Some(self.renamed(n, whole, e, equal)?));
        }
        let k = trailing_zeros(&c);
        if k == 0 {
            let less = k1_arena::nat::sub(&c, &[1]).unwrap();
            let rest = self.number(less.clone())?;
            let rest = self.call("BvDecide::multiplied", &[rest, e])?;
            let Some(n) = self.times(less, e)? else { return Ok(None) };
            let rest = self.copy(rest)?;
            self.numbers.insert(rest, Some(n));
            return self.sum(e, rest);
        }
        let odd = k1_arena::nat::divide(&c, &power(k)).unwrap().0;
        let Some(n) = self.times(odd.clone(), e)? else { return Ok(None) };
        let m = n.width + k;
        let [from, to, k_term, odd] = [self.small(n.width)?, self.small(m)?, self.small(k)?, self.number(odd)?];
        let less = self.call("BvDecide::multiplied", &[odd, e])?;
        let limit = self.call("BvDecide::limit", &[k_term])?;
        let split = self.call("BvDecide::multiplied", &[limit, less])?;
        let x = self.call("BvDecide::wide", &[from, to, n.word])?;
        let word = self.call("BitVec::shift_left", &[to, x, k_term])?;
        let args = [from, to, k_term, less, n.word, n.proof, self.checked()?];
        let proof = self.call("BvDecide::product_number", &args)?;
        let equal = self.call("BvDecide::times_power", &[k_term, odd, e])?;
        Ok(Some(self.renamed(Number { width: m, word, proof }, whole, split, equal)?))
    }

    // Propositions.

    /// Remember the first part of a proposition that can't be read.
    fn unread(&mut self, p: Local) -> Result<Option<Judged>> {
        self.refused.get_or_insert(p);
        Ok(None)
    }

    /// A proposition as a bit, if it is about words and bits.
    pub(super) fn proposition(&mut self, p: Local) -> Result<Option<Judged>> {
        let (op, p, args) = self.exposed(p)?;
        let judged = |bit, reflects| Ok(Some(Judged { bit, reflects, words: None }));
        match (op, &args[..]) {
            (Some(op @ (Op::Both | Op::Either | Op::Agree)), &[a, b]) => {
                let Some(x) = self.proposition(a)? else { return Ok(None) };
                let Some(y) = self.proposition(b)? else { return Ok(None) };
                let (bit, lemma) = match op {
                    Op::Both => ("Bool::and", "BvDecide::both_hold"),
                    Op::Either => ("Bool::or", "BvDecide::one_holds"),
                    _ => ("BvDecide::equal_bits", "BvDecide::agree_hold"),
                };
                return judged(self.call(bit, &[x.bit, y.bit])?, self.call(lemma, &[a, b, x.bit, y.bit, x.reflects, y.reflects])?);
            }
            (Some(Op::SignedLess), &[n, a, b]) => {
                self.width(n)?;
                return judged(self.call("BitVec::signed_lt_bit", &args)?, self.call("BvDecide::signed_less_words", &[n, a, b])?);
            }
            (Some(Op::SignedAtMost), &[n, a, b]) => {
                self.width(n)?;
                let less = self.call("BitVec::signed_lt_bit", &[n, b, a])?;
                return judged(self.call("Bool::not", &[less])?, self.call("BvDecide::signed_at_most_words", &[n, a, b])?);
            }
            (Some(op @ (Op::AtMost | Op::Less)), &[a, b]) => {
                if self.numeral(a)?.is_none() || self.numeral(b)?.is_none() { return self.unread(p) }
                let (first, lemma) = if op == Op::Less { (self.el.a.put(N::Succ(a))?, "BvDecide::number_less") } else { (a, "BvDecide::number_at_most") };
                return judged(self.call("BvDecide::at_most_number_bit", &[first, b])?, self.call(lemma, &[a, b])?);
            }
            _ => {}
        }
        match self.el.a.get(p) {
            N::Empty(_) => judged(self.bool(false)?, self.call("BvDecide::never", &[])?),
            N::Unit(_) => judged(self.bool(true)?, self.call("BvDecide::always", &[])?),
            N::Pi(a, b) if !self.el.a.depends_on(b, 0, self.d)? => {
                let b = self.el.a.sub(b, self.zero)?;
                let Some(x) = self.proposition(a)? else { return Ok(None) };
                let Some(y) = self.proposition(b)? else { return Ok(None) };
                let no = self.call("Bool::not", &[x.bit])?;
                judged(self.call("Bool::or", &[no, y.bit])?, self.call("BvDecide::follows", &[a, b, x.bit, y.bit, x.reflects, y.reflects])?)
            }
            N::Id(ty, a, b) => {
                let ty = self.el.a.whnf(self.el.module, ty, self.d)?;
                let (family, args) = self.el.a.head_args(ty);
                match (family, &args[..]) {
                    (N::Nat, _) => {
                        if self.numeral(a)?.is_none() || self.numeral(b)?.is_none() { return self.unread(p) }
                        judged(self.call("BvDecide::same_number_bit", &[a, b])?, self.call("BvDecide::equal_numbers", &[a, b])?)
                    }
                    (N::Global(id, _), &[n]) if Some(id) == self.el.module.known("BitVec") => {
                        self.width(n)?;
                        let words = [n, a, b];
                        let bit = self.call("BitVec::eq_bit", &words)?;
                        let reflects = self.call("BvDecide::equal_words", &words)?;
                        Ok(Some(Judged { bit, reflects, words: Some(words) }))
                    }
                    (N::Global(id, _), []) if Some(id) == self.el.module.known("Bool") => match self.known_bit(b)? {
                        Some(true) => judged(a, self.call("BvDecide::true_bit", &[a])?),
                        Some(false) => judged(self.call("Bool::not", &[a])?, self.call("BvDecide::false_bit", &[a])?),
                        None => judged(self.call("BvDecide::equal_bits", &[a, b])?, self.call("BvDecide::equal_bools", &[a, b])?),
                    },
                    _ => self.unread(p),
                }
            }
            _ => Ok(None),
        }
    }
}
