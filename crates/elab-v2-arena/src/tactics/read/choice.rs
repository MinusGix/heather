//! Choices that are kept. A value of a type with several constructors, such as
//! `Option<u64>`, is usually taken apart where it is made, and then the code only
//! goes to one place or another. It has to be held when it is part of a struct
//! or of the state of a loop, when it is passed, and when a `let` names it and
//! it is used later, or more than once.
//!
//! It is held as which constructor it is, and then the fields. Constructors
//! share the places for their fields. A constructor that has nothing for a place
//! puts a constant there. So for `inductive Shape { dot, square(u64), box(u64, u64) }`
//! there is a number below 3 and two words, and `square(5)` is held as 1, 5, 0.
use super::*;

/// Keep the word belonging to an owned value next to it when the state
/// of a loop passes through a choice. A return may carry an extra error
/// word before (fd, channel), and a break a counter after it. Letting
/// the error take the descriptor's place would split the handle at the
/// join. The same rule keeps a vector's room with its block.
fn field_slots(slots: &mut Vec<Ty>, tags: usize, fields: &[Ty]) -> Vec<usize> {
    let mut mine = vec![None; fields.len()];
    let free = |slots: &[Ty], mine: &[Option<usize>], u| {
        (tags..slots.len()).find(|&j| slots[j] == u && !mine.contains(&Some(j)))
    };
    for (i, &u) in fields.iter().enumerate() {
        if u.is_uninhabited_in_sum() && let Some(j) = free(slots, &mine, u) {
            mine[i] = Some(j);
            if i > 0 && j > tags && matches!(fields[i - 1], Ty::Word(_)) && fields[i - 1] == slots[j - 1] {
                mine[i - 1] = Some(j - 1);
            }
        }
    }
    for (i, &u) in fields.iter().enumerate() {
        if mine[i].is_none() {
            mine[i] = Some(free(slots, &mine, u).unwrap_or_else(|| { slots.push(u); slots.len() - 1 }));
        }
    }
    mine.into_iter().map(Option::unwrap).collect()
}

/// How values of a type are held. The terms belong to the present context.
pub(super) struct Kept {
    ty: Local,
    ctors: Vec<Way>,
    /// Which constructor it is, unless there is only one, and then the fields.
    slots: Vec<Ty>,
    tagged: bool,
    /// The slots with the parts of each constructor.
    of: Vec<Vec<usize>>,
}

impl Kept {
    /// The order in which the code asks for the constructors. The tag of two is
    /// a bit that says whether it is the second one.
    fn order(&self) -> Vec<usize> { if self.ctors.len() == 2 { vec![1, 0] } else { (0..self.ctors.len()).collect() } }

    fn tags(&self) -> usize { usize::from(self.tagged) }

    /// Which part of constructor `k` is in slot `j`.
    fn part(&self, k: usize, j: usize) -> Option<usize> { self.of[k].iter().position(|&i| i == j) }
}

/// A held choice that is taken apart: where it is, and where each constructor goes.
struct Asked<'x> { at: &'x [(usize, Ty)], dest: &'x Dest, labels: &'x [usize] }

impl Reader<'_, '_, '_> {
    /// Whether a field of these constructors is a choice that nothing can hold.
    fn has_no_place(&mut self, ctors: &[Way]) -> Result<bool> {
        for (_, domains, _) in ctors {
            let mut lost = false;
            for &a in domains {
                lost = lost || self.is_nowhere(a)?;
                self.t.ctx.push(a);
            }
            for _ in domains { self.t.ctx.pop(); }
            if lost { return Ok(true) }
        }
        Ok(false)
    }

    /// Whether this is a choice that nothing can hold, since it has a thing in it such as the output of a
    /// program, or a struct with such a choice.
    pub(super) fn is_nowhere(&mut self, ty: Local) -> Result<bool> {
        if self.machine(ty)?.is_some() || self.lent(ty)?.is_some() || self.word_block_item(ty)?.is_some() || self.ch_block_item(ty)?.is_some() { return Ok(false) }
        if let Some((id, ..)) = self.choices(ty)? { return Ok(id != self.t.known("Or")? && self.kept(ty)?.is_none()) }
        let x = self.t.put(N::Triv(0))?;
        for (_, ty) in self.fields(ty, x)?.unwrap_or_default() { if self.is_nowhere(ty)? { return Ok(true) } }
        Ok(false)
    }

    /// A mutating call returns (answer, updated arguments). If its answer
    /// has no tag representation, give each constructor its own return way
    /// and pass the updated arguments at the end of *every* way.
    pub(super) fn paired_choice(&mut self, ty: Local) -> Result<Option<(Local, Local)>> {
        let ty = self.t.whnf(ty)?;
        let (N::Global(id, _), args) = self.t.el.a.head_args(ty) else { return Ok(None) };
        if id != self.t.id("Pair") || args.len() != 2 { return Ok(None) }
        let (a, b) = (args[0], args[1]);
        let Some((id, _, _, cs)) = self.choices(a)? else { return Ok(None) };
        if id == self.t.known("Or")? || id == self.t.id("Pass") || cs.len() < 2 || self.kept(a)?.is_some() {
            return Ok(None)
        }
        Ok(Some((a, b)))
    }

    /// Carry the state in the same tuple as the constructor's fields.
    /// The terms of the state live outside the constructor's binders.
    pub(super) fn carried(&mut self, fields: &[Local], domains: &[Local], by: usize, state: &[(Local, Ty)]) -> Result<Vec<Local>> {
        let mut xs = self.handed(domains, fields, by)?;
        for &(x, _) in state { xs.push(self.t.shift(x, by)?); }
        Ok(xs)
    }

    /// How a sum paired with updated arguments leaves a call.
    pub(super) fn paired_out(&mut self, ty: Local, a: Local, b: Local, outs: &[Vec<Ty>]) -> Result<Local> {
        self.t.ctx.push(ty);
        let (a, b, v) = (self.t.shift(a, 1)?, self.t.shift(b, 1)?, self.t.var(0)?);
        let e = self.t.call("Pair::fst", &[a, b, v])?;
        let rest = self.t.call("Pair::snd", &[a, b, v])?;
        let state = self.parts(b, rest)?;
        let (a, ctors) = self.choice(a)?.unwrap();
        let ways = self.t.ways(outs.iter())?;
        let left = self.t.left(ways)?;
        let body = self.by_cases(a, left, &ctors, e, |me, k, fields| {
            let xs = me.carried(fields, &ctors[k].1, fields.len(), &state)?;
            let xs = me.t.tuple(&outs[k], &xs)?;
            me.leaving(outs, k, xs)
        })?;
        self.t.leave(body)
    }

    /// A constructor and the state that goes with it. Both are handed on
    /// directly, without reserving a place for an absent payload.
    pub(super) fn leave_paired(&mut self, types: Vec<Local>, pair: Vec<Src>, line: &mut Line, dest: &Dest, labels: &[usize]) -> Result<Read> {
        let answer = self.view(Exp { head: pair[0].clone(), args: vec![] }, line)?;
        let View::Make { head, params, fields } = answer else {
            let x = self.view_term(&answer)?;
            let state = self.t.term(&pair[1])?;
            return self.pair_by_cases(types[0], types[1], x, state, line, dest)
        };
        let N::Global(id, ls) = self.t.el.a.get(head) else { return Err(err("expected a constructor")) };
        let family = self.t.el.module.built_by(id).unwrap();
        let k = labels[(id - self.t.el.module.families[&family].first_constructor()) as usize];
        let (x, mut at) = self.made(id, ls, head, params, &fields, line)?;
        let (y, rest) = self.field_value(&pair[1], types[1], line)?;
        at.extend(rest);
        let value = self.t.call("Pair::mk", &[types[0], types[1], x, y])?;
        self.jump(k, &at, value, line, dest)
    }

    /// (answer, state) when the answer needs a match of its own. Distribute
    /// the pairing over the constructors and justify the change by cases.
    fn pair_by_cases(&mut self, a: Local, b: Local, x: Local, state: Local, line: &Line, dest: &Dest) -> Result<Read> {
        let (a, ctors) = self.choice(a)?.unwrap();
        let ty = self.t.call("Pair", &[a, b])?;
        let arm = |me: &mut Self, k: usize, fields: &[Local]| -> Result<Local> {
            let n = fields.len();
            let ctor = me.t.shift(ctors[k].0, n)?;
            let v = me.t.apply(ctor, fields)?;
            let (a, b, state) = (me.t.shift(a, n)?, me.t.shift(b, n)?, me.t.shift(state, n)?);
            me.t.call("Pair::mk", &[a, b, v, state])
        };
        let after = self.by_arms(a, ty, &ctors, arm)?;
        self.t.ctx.push(a);
        let (v, after1) = (self.t.var(0)?, self.t.shift(after, 1)?);
        let (a1, b1, state1) = (self.t.shift(a, 1)?, self.t.shift(b, 1)?, self.t.shift(state, 1)?);
        let lhs = self.t.call("Pair::mk", &[a1, b1, v, state1])?;
        let rhs = self.t.apply(after1, &[v])?;
        let ty1 = self.t.shift(ty, 1)?;
        let eq = self.t.put(N::Id(ty1, lhs, rhs))?;
        let motive = self.t.leave(eq)?;
        let mut same = self.recursor_of(a, motive)?;
        for (k, (_, domains, _)) in ctors.iter().enumerate() {
            for &d in domains { self.t.ctx.push(d); }
            let fields = (0..domains.len()).rev().map(|i| self.t.var(i)).collect::<Result<Vec<_>>>()?;
            let v = arm(self, k, &fields)?;
            let ty = self.t.shift(ty, domains.len())?;
            let mut is = self.t.refl(ty, v)?;
            for _ in domains { is = self.t.leave(is)?; }
            same = self.t.apply(same, &[is])?;
        }
        let before = self.t.call("Pair::mk", &[a, b, x, state])?;
        let after = self.t.apply(after, &[x])?;
        let same = self.t.apply(same, &[x])?;
        let env = self.t.at(line.scope.env)?;
        let small = self.t.call("Small", &[line.scope.ts, env])?;
        self.t.ctx.push(small);
        let equation = [ty1, self.t.shift(before, 1)?, self.t.shift(after, 1)?, self.t.shift(same, 1)?];
        let expr = self.t.exp(equation[2]);
        let rest = self.tail(expr, ty1, line.scope.clone(), dest)?;
        self.by_equation(equation, rest, &line.scope, dest)
    }

    /// A field of a struct that nothing can hold, as a match on it: what comes before the struct, and the motive.
    pub(super) fn taken_apart(&mut self, family: u32, ls: u32, params: &[Local], field: u32) -> Result<Option<(Local, Local)>> {
        let ty = self.t.put(N::Global(family, ls))?;
        let ty = self.t.apply(ty, params)?;
        if !self.is_nowhere(ty)? { return Ok(None) }
        let head = self.t.put(N::Global(field, ls))?;
        let head = self.t.apply(head, params)?;
        self.t.ctx.push(ty);
        let mut inputs = params.iter().map(|&p| self.t.shift(p, 1)).collect::<Result<Vec<_>>>()?;
        inputs.push(self.t.var(0)?);
        let of = self.t.el.a.fields(self.t.el.module, field, ls, &inputs)?;
        let of = self.t.copy(of)?;
        Ok(Some((head, self.t.leave(of)?)))
    }

    /// `match (match x { p => a, q => b }) { … }` as `match x { p => match a { … }, q => match b { … } }`. So a choice in a
    /// choice is known where it is made, and nothing has to hold it. A `return` in a loop makes one, if the function
    /// is lent a thing. It is the same for a field of a struct, `(match x { p => a, q => b }).fst`: `disk.open(name)`
    /// gives a file or an error, and the disk.
    pub(super) fn inward(&mut self, cases: &Cases, ty: Local, line: &mut Line, dest: &Dest) -> Result<Option<Read>> {
        let View::Run(_, Run::Cases(on)) = &cases.on else { return Ok(None) };
        if !cases.extra.is_empty() { return Ok(None) }
        let motive = self.t.whnf(cases.motive)?;
        let N::Lam(whole, result) = self.t.el.a.get(motive) else { return Ok(None) };
        if self.t.el.a.depends_on(result, 0, 0)? { return Ok(None) }
        // A match on the result of an `&mut` call sees the first field of a
        // pair. Push the match and the projection through the same choice.
        // Otherwise a join would forget which arm produced the second field,
        // and reading the updated argument would run the call again.
        let mut on = on.as_ref();
        let mut fields = vec![];
        while on.arms.is_empty() && on.extra.is_empty() && self.t.el.module.families[&on.family].eta {
            let View::Run(_, Run::Cases(inner)) = &on.on else { return Ok(None) };
            fields.push((on.head, on.motive));
            on = inner;
        }
        // Even when each arm fits alone, their union may have no place
        // (a file exists only in Ok). Keep the next match, e.g. the one
        // after map_err, under the arm that also knows the updated disk.
        if fields.is_empty() && !self.is_nowhere(whole)? { return Ok(None) }
        let on_motive = self.t.whnf(on.motive)?;
        let N::Lam(from, mut m_body) = self.t.el.a.get(on_motive) else { return Ok(None) };
        let mut extra_doms = vec![];
        for _ in 0..on.extra.len() {
            m_body = self.t.whnf(m_body)?;
            let N::Pi(dom, rest) = self.t.el.a.get(m_body) else { return Ok(None) };
            extra_doms.push(dom);
            m_body = rest;
        }
        let (from, ways) = if on.family == self.boolean {
            let made = [self.bit(false)?, self.bit(true)?];
            (from, made.map(|b| (b, vec![], vec![])).to_vec())
        } else if let Some(choice) = self.choice(from)? { choice } else { return Ok(None) };
        let outer = cases.arms.iter().map(|a| self.t.term(a)).collect::<Result<Vec<_>>>()?;
        let inner = on.arms.iter().map(|a| self.t.term(a)).collect::<Result<Vec<_>>>()?;
        let extra_terms = on.extra.iter().map(|a| self.t.term(a)).collect::<Result<Vec<_>>>()?;
        let x = self.view_term(&on.on)?;
        let mut outer = self.t.apply(cases.head, &outer)?;
        if let Some(&(_, motive)) = fields.last() {
            let projected = self.t.whnf(motive)?;
            let N::Lam(pair, _) = self.t.el.a.get(projected) else { return Ok(None) };
            let mut x = self.t.var(0)?;
            for (f, _) in fields.iter().rev() {
                let f = self.t.shift(*f, 1)?;
                x = self.t.apply(f, &[x])?;
            }
            let f = self.t.shift(outer, 1)?;
            let body = self.t.apply(f, &[x])?;
            outer = self.t.lam(pair, body)?;
        }
        let before = self.t.apply(on.head, &inner)?;
        let m = extra_doms.len();

        // The new arms, and that each is what the two matches gave.
        let (mut arms, mut same) = (vec![], vec![]);
        for ((ctor, domains, _), &arm) in ways.iter().zip(&inner) {
            for &a in domains { self.t.ctx.push(a); }
            let n = domains.len();
            let fields = (0..n).rev().map(|i| self.t.var(i)).collect::<Result<Vec<_>>>()?;
            let mut arm_extra_doms = vec![];
            if m > 0 {
                let ctor_s = self.t.shift(*ctor, n)?;
                let ctor_val = self.t.apply(ctor_s, &fields)?;
                let on_motive_s = self.t.shift(on_motive, n)?;
                let mut cur = self.t.apply(on_motive_s, &[ctor_val])?;
                for _ in 0..m {
                    cur = self.t.whnf(cur)?;
                    let N::Pi(dom, rest) = self.t.el.a.get(cur) else {
                        for _ in 0..n + arm_extra_doms.len() { self.t.ctx.pop(); }
                        return Ok(None);
                    };
                    arm_extra_doms.push(dom);
                    self.t.ctx.push(dom);
                    cur = rest;
                }
            }
            let total = n + m;
            let all_vars = (0..total).rev().map(|i| self.t.var(i)).collect::<Result<Vec<_>>>()?;
            let (outer_s, arm_s, ty_s) = (self.t.shift(outer, total)?, self.t.shift(arm, total)?, self.t.shift(ty, total)?);
            let arm_val = self.t.apply(arm_s, &all_vars)?;
            let mut arm_val = self.t.apply(outer_s, &[arm_val])?;
            let mut is = self.t.refl(ty_s, arm_val)?;
            for &dom in arm_extra_doms.iter().rev() { (arm_val, is) = (self.t.lam(dom, arm_val)?, self.t.leave(is)?); }
            for &a in domains.iter().rev() { (arm_val, is) = (self.t.lam(a, arm_val)?, self.t.leave(is)?); }
            arms.push(arm_val);
            same.push(is);
        }
        let mut after_motive_body = self.t.shift(ty, 1 + m)?;
        for &dom in extra_doms.iter().rev() { after_motive_body = self.t.put(N::Pi(dom, after_motive_body))?; }
        let after_motive = self.t.lam(from, after_motive_body)?;
        let after = self.recursor_of(from, after_motive)?;
        let after = self.t.apply(after, &arms)?;

        self.t.ctx.push(from);
        for &dom in &extra_doms { self.t.ctx.push(dom); }
        let y = self.t.var(m)?;
        let extra_vars = (0..m).rev().map(|i| self.t.var(i)).collect::<Result<Vec<_>>>()?;
        let (ty1, outer1, before1, after1) = (self.t.shift(ty, 1 + m)?, self.t.shift(outer, 1 + m)?, self.t.shift(before, 1 + m)?, self.t.shift(after, 1 + m)?);
        let mut b_args = vec![y];
        b_args.extend_from_slice(&extra_vars);
        let left = self.t.apply(before1, &b_args)?;
        let left = self.t.apply(outer1, &[left])?;
        let right = self.t.apply(after1, &b_args)?;
        let mut claim = self.t.put(N::Id(ty1, left, right))?;
        for &dom in extra_doms.iter().rev() {
            self.t.ctx.pop();
            claim = self.t.put(N::Pi(dom, claim))?;
        }
        let claim = self.t.leave(claim)?;
        let is = self.recursor_of(from, claim)?;
        let is = self.t.apply(is, &same)?;
        let mut x_args = vec![x];
        x_args.extend_from_slice(&extra_terms);
        let is = self.t.apply(is, &x_args)?;
        let left = self.t.apply(before, &x_args)?;
        let left = self.t.apply(outer, &[left])?;
        let right = self.t.apply(after, &x_args)?;

        let env = self.t.at(line.scope.env)?;
        let small = self.t.call("Small", &[line.scope.ts, env])?;
        self.t.ctx.push(small);
        let equation = [self.t.shift(ty, 1)?, self.t.shift(left, 1)?, self.t.shift(right, 1)?, self.t.shift(is, 1)?];
        let e = self.t.exp(equation[2]);
        let rest = self.tail(e, equation[0], line.scope.clone(), dest)?;
        self.by_equation(equation, rest, &line.scope, dest).map(Some)
    }

    /// How a choice is held, if `ty` is one. A disjunction is a proof, and a pass
    /// of a loop says where the code goes next. Neither is a value to hold.
    pub(super) fn kept(&mut self, ty: Local) -> Result<Option<Rc<Kept>>> {
        let ty = self.t.whnf(ty)?;
        if let Some(kept) = self.choices_kept.get(&ty) { return Ok(kept.clone()) }
        let kept = self.how_kept(ty)?.map(Rc::new);
        self.choices_kept.insert(ty, kept.clone());
        Ok(kept)
    }

    fn how_kept(&mut self, ty: Local) -> Result<Option<Kept>> {
        let Some((id, _, _, ctors)) = self.choices(ty)? else { return Ok(None) };
        if ctors.is_empty() || ctors.len() > 256 || id == self.t.known("Or")? || id == self.t.id("Pass") { return Ok(None) }
        let (ty, ctors) = self.choice(ty)?.unwrap();
        if self.has_no_place(&ctors)? { return Ok(None) }
        let tagged = ctors.len() > 1;
        let mut slots = match ctors.len() { 1 => vec![], 2 => vec![Ty::Bit], _ => vec![Ty::Word(Width::W8)] };
        let of: Vec<_> = ctors.iter().map(|(_, _, us)| {
            field_slots(&mut slots, usize::from(tagged), us)
        }).collect();
        // A constructor without the thing would have to have one all the same. So each has it, as when
        // a loop goes on with an output or is left with one. And a block would have to be taken for it.
        if (0..slots.len()).any(|j| slots[j].is_uninhabited_in_sum() && !of.iter().all(|mine| mine.contains(&j))) { return Ok(None) }
        Ok(Some(Kept { ty, ctors, slots, tagged, of }))
    }

    /// What is in each place for the choice `x`.
    pub(super) fn kept_parts(&mut self, kept: &Kept, x: Local) -> Result<Vec<(Local, Ty)>> {
        (0..kept.slots.len()).map(|j| Ok((self.slot(kept, j, x)?, kept.slots[j]))).collect()
    }

    fn slot(&mut self, kept: &Kept, j: usize, x: Local) -> Result<Local> {
        let t = kept.slots[j];
        let ty = self.t.val(t)?;
        self.by_cases(kept.ty, ty, &kept.ctors, x, |me, k, fields| {
            if j < kept.tags() { return me.tag(kept, k) }
            match kept.part(k, j) {
                Some(i) => Ok(me.handed(&kept.ctors[k].1, fields, fields.len())?[i]),
                None => me.nothing(t),
            }
        })
    }

    /// The fields of `x`, if it is constructor `k`, as one tuple.
    fn slots_of(&mut self, kept: &Kept, k: usize, x: Local) -> Result<Local> {
        let xs = kept.of[k].iter().map(|&j| self.slot(kept, j, x)).collect::<Result<Vec<_>>>()?;
        self.t.tuple(&kept.ctors[k].2, &xs)
    }

    fn tag(&mut self, kept: &Kept, k: usize) -> Result<Local> {
        if kept.ctors.len() == 2 { self.bit(k == 1) } else { self.word_of(Width::W8, k) }
    }

    fn word_of(&mut self, w: Width, n: usize) -> Result<Local> {
        let (bits, n) = (self.t.number(w.bits() as usize)?, self.t.number(n)?);
        self.known_call("BitVec::of_nat", &[bits, n])
    }

    fn known_call(&mut self, name: &str, args: &[Local]) -> Result<Local> {
        let f = self.t.known(name)?;
        let f = self.t.global_id(f)?;
        self.t.apply(f, args)
    }

    /// What is in a place that a constructor has nothing for.
    fn nothing(&mut self, t: Ty) -> Result<Local> {
        match t {
            Ty::Bit => self.bit(false),
            Ty::Word(w) => self.word_of(w, 0),
            Ty::Buffer(w) => {
                let elem = self.t.val(Ty::Word(w))?;
                self.t.list_of(elem, &[])
            }
            Ty::Thing(_) | Ty::Block(_) | Ty::DiskPool | Ty::Channel | Ty::ChBlock => unreachable!("each constructor has it"),
            Ty::Lanes(n, w) => {
                let (word, n, zero) = (self.t.val(Ty::Word(w))?, self.t.number(n as usize)?, self.word_of(w, 0)?);
                self.t.call("Lanes::all", &[word, n, zero])
            }
            Ty::Answers(n) => {
                let (bit, n, no) = (self.t.val(Ty::Bit)?, self.t.number(n as usize)?, self.bit(false)?);
                self.t.call("Lanes::all", &[bit, n, no])
            }
        }
    }

    /// The places of a constructor that was just made, given those of its parts.
    pub(super) fn keep(&mut self, kept: &Kept, k: usize, at: &[(usize, Ty)], line: &mut Line) -> Result<Vec<(usize, Ty)>> {
        let mut out = vec![];
        for (j, &t) in kept.slots.iter().enumerate() {
            if let Some(i) = kept.part(k, j) { out.push(at[i]); continue }
            let x = if j < kept.tags() { self.tag(kept, k)? } else { self.nothing(t)? };
            let ty = self.t.val(t)?;
            out.push(self.value(&self.t.exp(x), ty, line)?.at[0]);
        }
        Ok(out)
    }

    /// Go to the label for the constructor that the held choice is, with its
    /// fields: `if tag == 0 { jump … } else { if tag == 1 { … } else { … } }`.
    pub(super) fn which(&mut self, held: &Held, ty: Local, line: &mut Line, dest: &Dest, labels: &[usize]) -> Result<Read> {
        let x = self.held(held.term)?;
        let kept = match self.kept(ty)? {
            Some(kept) if !kept.slots.is_empty() && held.at.len() == kept.slots.len() => kept,
            _ => return self.refuse(x, "there is no code that decides which constructor this is"),
        };
        if kept.tagged {
            let tag = self.slot(&kept, 0, x)?;
            let key = self.key(tag)?;
            self.note(key, Held { term: key, at: vec![held.at[0]] });
        }
        let at = self.hand_on(&held.at, line)?;
        self.ask(0, ty, x, line, &Asked { at: &at, dest, labels })
    }

    /// Whether `x` is constructor number `i` of the order, as a bit.
    fn asked(&mut self, kept: &Kept, i: usize, x: Local) -> Result<Local> {
        let tag = self.slot(kept, 0, x)?;
        if kept.ctors.len() == 2 { return Ok(tag) }
        let (bits, k) = (self.t.number(8)?, self.word_of(Width::W8, i)?);
        self.known_call("BitVec::eq_bit", &[bits, tag, k])
    }

    /// Ask from number `i` of the order on. The last `i` entries of the context
    /// say that it is none of those before.
    fn ask(&mut self, i: usize, ty: Local, x: Local, line: &mut Line, all: &Asked<'_>) -> Result<Read> {
        let kept = self.kept(ty)?.unwrap();
        if i + 1 == kept.ctors.len() { return self.found_out(i, false, ty, x, line, all) }
        let mark = self.log.len();
        let mut line = Line { scope: line.scope.clone(), steps: vec![], outs: line.outs.clone() };
        let bool_ = self.t.global_id(self.boolean)?;
        let asked = self.asked(&kept, i, x)?;
        let e = self.t.exp(asked);
        let bit = self.value(&e, bool_, &mut line)?;
        let mut arms = vec![];
        for yes in [false, true] {
            let c = self.bit(yes)?;
            let fact = self.t.put(N::Id(bool_, asked, c))?;
            self.t.ctx.push(fact);
            let (x, ty) = (self.t.shift(x, 1)?, self.t.shift(ty, 1)?);
            let read = if yes { self.found_out(i, true, ty, x, &line, all)? } else { self.ask(i + 1, ty, x, &mut line, all)? };
            let proof = self.t.at(read.proof)?;
            arms.push((read.code, self.t.leave(proof)?));
        }
        let ((no, n), (yes, y)) = (arms[0], arms[1]);
        // Whatever the answer is, the same is left to do.
        let (dest, b) = (all.dest, self.held(bit.term)?);
        let r = self.out(dest, x)?;
        self.t.ctx.push(bool_);
        let (b1, c) = (self.t.shift(b, 1)?, self.t.var(0)?);
        let fact = self.t.put(N::Id(bool_, b1, c))?;
        self.t.ctx.push(fact);
        let either = self.t.shift(r, 2)?;
        let either = self.t.leave(either)?;
        let either = self.t.leave(either)?;
        let (p, ts, env) = (self.program()?, line.scope.ts, self.t.at(line.scope.env)?);
        let (place, is) = (self.t.place(ts, bit.at[0])?, self.t.holds_at(Ty::Bit, b)?);
        let code = self.t.call("Code::branch", &[dest.ways, ts, place, yes, no])?;
        let proof = self.call_read("read_if", &[], &[p, dest.ways, ts, place, yes, no, env, b, is, either, y, n])?;
        let end = self.done(code, proof, x, dest)?;
        self.finish(line, end, dest, mark)
    }

    /// It is number `i` of the order: hand over its fields. The context ends
    /// with the answers: that it is none of those before, and, with `yes`, that
    /// it is this one. Otherwise there is no other left.
    fn found_out(&mut self, i: usize, yes: bool, ty: Local, x: Local, line: &Line, all: &Asked<'_>) -> Result<Read> {
        let (kept, dest) = (self.kept(ty)?.unwrap(), all.dest);
        let order = kept.order();
        let (k, answers) = (order[i], i + usize::from(yes));
        let at: Vec<_> = kept.of[k].iter().map(|&j| all.at[j]).collect();
        let left = self.t.left(dest.ways)?;
        // What the answers say of a choice `z`, at the end of the context.
        let bool_ = self.t.global_id(self.boolean)?;
        let answer = |me: &mut Self, j: usize, ty: Local, z: Local| -> Result<()> {
            let (ty, z) = (me.t.shift(ty, j)?, me.t.shift(z, j)?);
            let kept = me.kept(ty)?.unwrap();
            let (asked, c) = (me.asked(&kept, j, z)?, me.bit(yes && j == i)?);
            let fact = me.t.put(N::Id(bool_, asked, c))?;
            me.t.ctx.push(fact);
            Ok(())
        };
        // Then its fields are what is left to hand over: `leave(fields(z)) == out(z)`.
        let same = |me: &mut Self, ty: Local, z: Local| -> Result<(Local, Local)> {
            let (ty, z) = (me.t.shift(ty, answers)?, me.t.shift(z, answers)?);
            let kept = me.kept(ty)?.unwrap();
            let xs = me.slots_of(&kept, k, z)?;
            let r = me.out(dest, z)?;
            let leaves = me.leaving(&dest.outs, all.labels[k], xs)?;
            Ok((me.t.put(N::Id(left, leaves, r))?, r))
        };
        self.t.ctx.push(kept.ty);
        let (ty1, z) = (self.t.shift(ty, 1)?, self.t.var(0)?);
        for j in 0..answers { answer(self, j, ty1, z)?; }
        let mut motive = same(self, ty1, z)?.0;
        for _ in 0..answers {
            let fact = self.t.ctx.pop().unwrap();
            motive = self.t.put(N::Pi(fact, motive))?;
        }
        let motive = self.t.leave(motive)?;
        let mut is = self.recursor_of(kept.ty, motive)?;
        for (c, (ctor, domains, _)) in kept.ctors.iter().enumerate() {
            let made = self.enter_arm(*ctor, domains, x, kept.ty)?;
            let N::Id(ty, _, made) = self.t.el.a.get(made) else { unreachable!() };
            for j in 0..answers { answer(self, j, ty, made)?; }
            let (goal, r) = same(self, ty, made)?;
            let mut arm = if c == k { self.t.refl(left, r)? } else {
                // One of the answers is wrong for this constructor.
                let j = order.iter().position(|&o| o == c).unwrap().min(i);
                let h = self.t.var(answers - 1 - j)?;
                self.known_call(if j < i { "impossible_tf" } else { "impossible_ft" }, &[goal, h])?
            };
            for _ in 0..answers + domains.len() { arm = self.t.leave(arm)?; }
            is = self.t.apply(is, &[arm])?;
        }
        is = self.t.apply(is, &[x])?;
        for j in (0..answers).rev() { let h = self.t.var(j)?; is = self.t.apply(is, &[h])?; }
        self.jump_as(all.labels[k], &at, x, is, line, dest)
    }

    /// A call that gives back a choice, which has to be held. It is taken apart
    /// and made again: `match f(x) { None => None, Some(y) => Some(y) }`.
    pub(super) fn made_again(&mut self, view: View, ty: Local, line: &mut Line, dest: &Dest) -> Result<Read> {
        let x = self.view_term(&view)?;
        let (ty, ctors) = self.choice(ty)?.unwrap();
        let N::Global(family, _) = self.t.el.a.head_of(ty) else { unreachable!() };
        let motive = { let to = self.t.shift(ty, 1)?; self.t.lam(ty, to)? };
        let head = self.recursor_of(ty, motive)?;
        let arms = ctors.iter().map(|c| self.t.src(c.0)).collect();
        let rest = self.split(Cases { family, head, motive, arms, on: view, extra: vec![] }, ty, line, dest)?;
        // For any `z`, `z == match z { … }`: for each constructor by `Refl`.
        self.t.ctx.push(ty);
        let (ty1, z) = (self.t.shift(ty, 1)?, self.t.var(0)?);
        let (ty1, there) = self.choice(ty1)?.unwrap();
        let again = self.by_cases(ty1, ty1, &there, z, |me, k, fields| {
            let ctor = me.t.shift(there[k].0, fields.len())?;
            me.t.apply(ctor, fields)
        })?;
        let same = self.t.put(N::Id(ty1, z, again))?;
        let motive = self.t.leave(same)?;
        let mut is = self.recursor_of(ty, motive)?;
        for (ctor, domains, _) in &ctors {
            let made = self.enter_arm(*ctor, domains, x, ty)?;
            let N::Id(ty, _, made) = self.t.el.a.get(made) else { unreachable!() };
            let mut arm = self.t.refl(ty, made)?;
            for _ in domains { arm = self.t.leave(arm)?; }
            is = self.t.apply(is, &[arm])?;
        }
        is = self.t.apply(is, &[x])?;
        let (p, env, out, h, y) = (self.program()?, self.t.at(line.scope.env)?, self.t.at(dest.out)?, self.t.at(rest.proof)?, self.t.at(rest.value)?);
        let proof = self.call_read("read_same", &[ty], &[p, dest.ways, line.scope.ts, rest.code, env, out, x, y, is, h])?;
        self.done(rest.code, proof, x, dest)
    }
}
