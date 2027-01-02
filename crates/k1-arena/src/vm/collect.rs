//! Reclaim temporary values during a single long reduction. The interpreter
//! stops between instructions. Copy reachable objects once, preserving sharing
//! and cycles, and update their pointers. Headers, limbs and indices into NbE
//! or compiled code are never interpreted as VM values.
use super::*;

struct Copying<'a> {
    heap: &'a [u64],
    thunks: &'a [VmThunk],
    units: &'a [Arc<CompiledUnit>],
    moved: Vec<u32>,
    moved_thunks: Vec<u32>,
    new_heap: Vec<u64>,
    new_thunks: Vec<VmThunk>,
    /// Ranges of tagged values in the new heap still to visit.
    pending: Vec<std::ops::Range<usize>>,
}

impl Copying<'_> {
    /// Each old address has at most one new address. A capture list can
    /// be empty, in which case its offset does not name an allocation.
    fn block(&mut self, off: usize, header: usize, count: usize) -> u32 {
        if header + count == 0 { return 0 }
        if self.moved[off] != 0 { return self.moved[off] - 1 }
        let new = self.new_heap.len();
        self.moved[off] = new as u32 + 1;
        self.new_heap.extend_from_slice(&self.heap[off..off + header + count]);
        if count != 0 { self.pending.push(new + header..new + header + count); }
        new as u32
    }

    fn thunk(&mut self, old: u32) -> u32 {
        let i = old as usize;
        if self.moved_thunks[i] != 0 { return self.moved_thunks[i] - 1 }
        let new = self.new_thunks.len() as u32;
        self.moved_thunks[i] = new + 1;
        self.new_thunks.push(self.thunks[i]);
        new
    }

    fn value(&mut self, v: VmVal) -> VmVal {
        let p = v.payload();
        let i = p as usize;
        let off = match v.tag() {
            TAG_NAT_SMALL | TAG_WORD_INLINE | TAG_NULLARY | TAG_ATOM | TAG_NBE => return v,
            TAG_CLOSURE if p & INLINE_CLOSURE != 0 => return v,
            TAG_THUNK => self.thunk(p as u32),
            TAG_WORD64 => self.block(i, 2, 0),
            TAG_NAT_BIG => self.block(i, 1 + self.heap[i] as usize, 0),
            TAG_WORD_BIG => self.block(i, 2 + self.heap[i + 1] as usize, 0),
            TAG_CTOR | TAG_PAP => self.block(i, 2, (self.heap[i] >> 32) as usize),
            TAG_NODE => self.block(i, 1, (self.heap[i] >> 32) as usize),
            TAG_PLUS => self.block(i, 0, 2),
            TAG_PAIR => self.block(i, 0, 3),
            TAG_CLOSURE => self.block(i, 2, (self.heap[i + 1] >> 32) as usize),
            TAG_BIND => {
                // Its domain is also a value, before the capture count.
                let fresh = self.moved[i] == 0;
                let new = self.block(i, 4, self.heap[i + 3] as usize);
                if fresh { self.pending.push(new as usize + 2..new as usize + 3); }
                new
            }
            _ => unreachable!(),
        };
        VmVal::new(v.tag(), u64::from(off))
    }

    fn prefix(&mut self, off: u32) -> u32 {
        let i = off as usize;
        self.block(i, 2, (self.heap[i + 1] >> 32) as usize)
    }

    fn cell(&mut self, t: &mut VmThunk) {
        match t {
            VmThunk::Done(v) => *v = self.value(*v),
            VmThunk::BlackHole | VmThunk::Ast { .. } | VmThunk::OpenAst { .. } => {}
            VmThunk::Chunk { cap_off, cap_len, .. } => {
                *cap_off = self.block(*cap_off as usize, 0, usize::from(*cap_len));
            }
            VmThunk::LazyAst { unit, spec, cap_off, .. } => {
                let len = self.units[*unit as usize].lazy_specs[*spec as usize].cap_from_parent.len();
                *cap_off = self.block(*cap_off as usize, 0, len);
            }
            VmThunk::ElimNat { off, .. } => *off = self.block(*off as usize, 0, 4),
            VmThunk::RecIh { rec_env, ctor, .. } => {
                *rec_env = self.prefix(*rec_env);
                *ctor = self.value(*ctor);
            }
            VmThunk::App { f, x } => {
                *f = self.value(*f);
                *x = self.value(*x);
            }
            VmThunk::ProjPair { p, .. } => *p = self.value(*p),
        }
    }

    fn continuation(&mut self, c: &mut VmCont, args: &mut [u64]) {
        // Each continuation owns a disjoint slice of cont_args. Skip
        // the metadata preceding the arguments of projections and switches.
        let (off, len) = match c {
            VmCont::Update(i) => { *i = self.thunk(*i); return }
            VmCont::ApplyArg(v) | VmCont::UnsquashEmpty(v) => { *v = self.value(*v); return }
            VmCont::TotalNat { acc, orig } => {
                *acc = self.value(*acc);
                *orig = self.value(*orig);
                return
            }
            VmCont::ProjPair(_) | VmCont::MemoCall { .. } | VmCont::ReturnFrame(_) => return,
            VmCont::StructProj { args_off, .. } | VmCont::SwitchRec { args_off, .. } => {
                let i = *args_off as usize;
                if let VmCont::SwitchRec { rec_env: Some(env), .. } = c { *env = self.prefix(*env); }
                (i + 2, (args[i] >> 32) as usize)
            }
            VmCont::SwitchNat { off, .. } | VmCont::AddStepConst(off) => (*off as usize, 4),
            VmCont::AddStepTarget(off) => (*off as usize, 5),
            VmCont::PairedSecond(off) => (*off as usize, 6),
            VmCont::ElimJ(off) | VmCont::ElimSquash(off) => (*off as usize, 3),
            VmCont::WholeWord(off) => (*off as usize + 2, 2),
            VmCont::FastOp { args_off_step, .. } => ((*args_off_step & ((1 << 28) - 1)) as usize, 4),
            VmCont::ZipGate { args_off, .. } => (*args_off as usize, 4),
        };
        for v in &mut args[off..off + len] { *v = self.value(VmVal(*v)).0; }
    }

    /// Scan copied cells and ranges iteratively. A deep list must not
    /// consume the Rust call stack.
    fn finish(mut self) -> (Vec<u64>, Vec<VmThunk>) {
        let mut i = 0;
        while i < self.new_thunks.len() || !self.pending.is_empty() {
            if let Some(range) = self.pending.pop() {
                for j in range { self.new_heap[j] = self.value(VmVal(self.new_heap[j])).0; }
            } else {
                let mut t = self.new_thunks[i];
                self.cell(&mut t);
                self.new_thunks[i] = t;
                i += 1;
            }
        }
        debug_assert!(self.new_heap.len() <= self.heap.len());
        debug_assert!(self.new_thunks.len() <= self.thunks.len());
        (self.new_heap, self.new_thunks)
    }
}

impl VmRuntime {
    #[cold]
    pub(super) fn collect(&mut self, current: &mut Option<VmVal>, target: &mut Option<VmVal>) {
        let mut copy = Copying {
            heap: &self.heap, thunks: &self.thunks, units: &self.units,
            moved: vec![0; self.heap.len()], moved_thunks: vec![0; self.thunks.len()],
            new_heap: vec![], new_thunks: vec![], pending: vec![],
        };
        for v in self.slots.iter_mut().chain(&mut self.stack).chain(current).chain(target)
            .chain(self.closed_ast.values_mut()).chain(self.nbe_lifted.values_mut()).chain(self.t_to_vm.values_mut())
        {
            *v = copy.value(*v);
        }
        for c in &mut self.conts { copy.continuation(c, &mut self.cont_args); }
        for (idx, original) in &mut self.blackholes {
            *idx = copy.thunk(*idx);
            copy.cell(original);
        }
        for key in &mut self.call_memo_stack {
            for v in &mut key.args[..usize::from(key.argc)] { *v = copy.value(VmVal(*v)).0; }
        }
        for (_, _, i) in &mut self.ast_to_writeback { *i = copy.thunk(*i); }
        for (_, v) in &mut self.nbe_to_writeback { *v = copy.value(*v); }
        (self.heap, self.thunks) = copy.finish();
        // These tables only save recomputation. Their keys or results
        // contain old VM addresses. Scratch vectors are empty on entry to
        // each instruction and contain no live roots.
        self.big_nat_intern.clear();
        self.divmod_memo.clear();
        self.branches = [None; 2];
        self.call_memo.clear();
        self.call_memo_prev.clear();
        self.readback_memo.clear();
        self.val_rb_v.clear();
        self.val_rb_t.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Swap a pair of numbers and increment the new first component.
    /// Each projection must reach through the suspended recursive calls
    /// even when the interpreter collects every few allocations.
    #[test]
    fn projections_survive_collection_inside_recursion() {
        use k1::Node::*;
        let n = Nat.expr();
        let pair = Sigma(n.clone(), n.clone()).expr();
        let base = Pair(pair.clone(), NatLit(2).expr(), NatLit(5).expr()).expr();
        let next = Pair(pair.clone(), Succ(Snd(Var(0).expr()).expr()).expr(), Fst(Var(0).expr()).expr()).expr();
        let step = Lam(n.clone(), Lam(pair.clone(), next).expr()).expr();
        let motive = Lam(n.clone(), pair).expr();
        let expr = Fst(ElimNat(motive, base, step, NatLit(31).expr()).expr()).expr();
        let answer = NatLit(21).expr();
        let claim = k1::Decl::Def {
            univ_params: 0, reducible: false,
            ty: Id(n.clone(), expr.clone(), answer.clone()).expr(),
            body: Refl(n, answer).expr(),
        };
        k1::Env::default().add(&claim, 1_000_000).unwrap();
        let mut db = Arena::new(true);
        db.doubts = Some(Default::default());
        let e = db.import(&expr).unwrap();
        let mut c = db.checker(0, Fuel::new(1_000_000));
        let t = c.delay(e, c.vm.env()).unwrap();
        let root = c.vm_ast_thunk(e, 0).ok().unwrap();
        let result = c.vm_eval_root(root, true, (18, 12)).ok().unwrap();
        let v = c.readback_val(result, &mut Default::default()).ok().unwrap();
        assert!(matches!(c.vm.val(v), Val::Lit(Num::Small(21))));
        c.vm_recheck(t, c.vm.thunk_src(t), true, v);
        assert_eq!(c.db.doubts.unwrap().vm_checks, 1);
    }

    #[test]
    fn a_suspended_call_keeps_its_shared_argument_even_on_bail() {
        let mut rt = VmRuntime::default();
        let junk = rt.alloc_heap(&[0; 200]).ok().unwrap();
        rt.alloc_thunk(VmThunk::ElimNat { off: junk, mode: NatMode::General }).ok().unwrap();
        let digit = VmVal::thunk(22).0;
        let n = rt.make_nat_limbs(&[digit, u64::MAX]).ok().unwrap();
        let plus = rt.make_plus(n, VmVal(PLUS_EXACT)).ok().unwrap();
        let shared = rt.alloc_thunk(VmThunk::Done(plus)).ok().unwrap();
        let ctor = rt.make_app_obj(TAG_CTOR, 59, 7, &[n, shared]).ok().unwrap();
        let rec_env = rt.alloc_heap(&[31, 5 | (1 << 32), shared.0]).ok().unwrap();
        let ih = rt.alloc_thunk(VmThunk::RecIh {
            rec_env, ctor, params: 1, field_idx: 0, member: 2,
        }).ok().unwrap();
        let closure = rt.make_closure(9, 7, 4, 1, &[ih, shared]).ok().unwrap();
        let pair = rt.make_pair(n, closure, shared).ok().unwrap();
        rt.enter_thunk(ih.payload() as u32);
        rt.call_memo_stack.push(CallKey { unit: 5, ls: 3, argc: 1, args: [shared.0, 0, 0, 0, 0, 0] });
        rt.conts.push(VmCont::MemoCall { start_rem: 10 });
        rt.cont_args.extend_from_slice(&[31 | (2 << 32), 5, shared.0, ctor.0]);
        rt.conts.push(VmCont::SwitchRec {
            params: 0, prefix: 1, indices: 0, args_off: 0, rec_env: Some(rec_env),
        });
        rt.nbe_to_writeback.push((T(0), shared));
        rt.ast_to_writeback.push((E(2), 4, ih.payload() as u32));
        rt.closed_ast.insert((E(2), 4), ih);
        rt.t_to_vm.insert(T(0), shared);
        rt.branches[0] = Some((rec_env, ctor));
        let (mut cur, mut target) = (Some(pair), Some(ih));
        rt.collect(&mut cur, &mut target);
        assert_eq!(rt.branches, [None; 2]);
        assert_eq!(rt.thunks.len(), 2);
        assert!(rt.heap.len() < 40);
        assert!(rt.big_nat_intern.is_empty());
        let ix = cur.unwrap().payload() as usize;
        let n = VmVal(rt.heap[ix]);
        let shared = rt.t_to_vm[&T(0)];
        let ih = target.unwrap();
        let (unit, chunk, ls, applied, env) = VmVal(rt.heap[ix + 1]).closure(&rt.heap);
        assert_eq!((unit, chunk, ls, applied), (9, 7, 4, 1));
        assert_eq!(&rt.heap[env], &[ih.0, shared.0]);
        assert_eq!(rt.heap[ix + 2], shared.0);
        assert_eq!(rt.closed_ast[&(E(2), 4)], ih);
        assert_eq!(rt.nbe_to_writeback[0].1, shared);
        assert_eq!(rt.ast_to_writeback[0].2 as u64, ih.payload());
        assert_eq!(rt.call_memo_stack[0].args[0], shared.0);
        assert_eq!(&rt.cont_args[..3], &[31 | (2 << 32), 5, shared.0]);
        let ctor = VmVal(rt.cont_args[3]);
        let VmCont::SwitchRec { rec_env: Some(env), .. } = rt.conts[2] else { panic!() };
        assert_eq!(rt.heap[env as usize + 2], shared.0);
        assert!(matches!(rt.conts[0], VmCont::Update(i) if u64::from(i) == ih.payload()));
        assert!(matches!(rt.thunks[ih.payload() as usize], VmThunk::BlackHole));
        rt.unwind_bail();
        let VmThunk::RecIh { rec_env, ctor: saved, .. } = rt.thunks[ih.payload() as usize] else { panic!() };
        assert_eq!((rec_env, saved), (env, ctor));
        let off = ctor.payload() as usize;
        assert_eq!(&rt.heap[off..off + 4], &[59 | (2 << 32), 7, n.0, shared.0]);
        let plus = rt.unwrap_done(shared).payload() as usize;
        assert_eq!(&rt.heap[plus..plus + 2], &[n.0, PLUS_EXACT]);
        let off = n.payload() as usize;
        assert_eq!(&rt.heap[off..off + 3], &[2, digit, u64::MAX]);
    }

    #[test]
    fn a_deep_list_relocates_without_recursion_or_copying_word_bits_as_pointers() {
        let mut rt = VmRuntime::default();
        let wt = WordType { nil: 0, cons: 1, bit: 2, of_nat: None };
        rt.alloc_heap(&[0; 17]).ok().unwrap();
        let bits = VmVal::thunk(9).0;
        let wide = rt.make_word_limbs(11, wt, 128, &[bits, bits]).ok().unwrap();
        let word = rt.make_word_u64(12, wt, 64, bits).ok().unwrap();
        let mut list = VmVal::nullary(0);
        for _ in 0..50_000 { list = rt.make_pair(wide, word, list).ok().unwrap(); }
        rt.stack.push(list);
        rt.slots.push(word);
        rt.nbe_lifted.insert(T(1), wide);
        rt.collect(&mut None, &mut None);
        assert_eq!(rt.heap.len(), 50_000 * 3 + 6);
        let (wide, word) = (rt.nbe_lifted[&T(1)], rt.slots[0]);
        let mut list = rt.stack[0];
        for _ in 0..50_000 {
            let i = list.payload() as usize;
            assert_eq!(&rt.heap[i..i + 2], &[wide.0, word.0]);
            list = VmVal(rt.heap[i + 2]);
        }
        assert_eq!(list, VmVal::nullary(0));
        assert_eq!(rt.heap[word.payload() as usize + 1], bits);
        let start = wide.payload() as usize + 2;
        assert_eq!(&rt.heap[start..start + 2], &[bits, bits]);
    }
}
