use super::*;

/// Telescopes run outermost first. Each domain sees the earlier binders.
/// IDs are all families, all constructors in member order, then all recursors.
/// A recursor takes parameters, all motives, all minors, indices and target.
/// Its last universe argument is the common motive level. Each motive abstracts
/// over the member's indices and target. Each minor takes all fields followed
/// by the induction hypotheses in recursive field order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndBlock {
    /// One nonrecursive, unindexed constructor. Projections replace recursors.
    pub eta: bool,
    pub univ_params: u16,
    pub params: Vec<E>,
    pub members: Vec<IndDecl>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndDecl {
    pub indices: Vec<E>,
    pub sort: L,
    pub ctors: Vec<CtorDecl>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CtorDecl {
    pub fields: Vec<FieldDecl>,
    pub result_indices: Vec<E>,
}
/// Recursion is only expressible as a final codomain with uniform parameters.
/// Ordinary expressions may mention only globals preceding this block.
/// Constructor fields see parameters and preceding fields, result indices see
/// all fields. Neither may depend on recursive children. In a recursive field,
/// `indices` also sees `tele`, and `member` is relative to this block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FieldDecl {
    Plain(E),
    Rec {
        member: u16,
        tele: Vec<E>,
        indices: Vec<E>,
    },
}
/// IDs are the family, projections in field order and finally Corec.
/// Projections take parameters, indices and target. Corec takes parameters,
/// a state family, one step per field, indices and initial state. Its last
/// universe argument is the state level. Steps abstract over indices and
/// state, with recursive results replaced by the state family.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoIndDecl {
    pub univ_params: u16,
    pub params: Vec<E>,
    pub indices: Vec<E>,
    pub sort: L,
    /// Independent observations in the parameter + index context. Rec uses member 0.
    pub fields: Vec<FieldDecl>,
}

pub(in crate::arena) enum Kind {
    Ind,
    Struct { params: usize, fields: usize },
    StructProj { ctor: u32, params: usize, field: usize },
    CoInd,
    Ctor {
        /// Eliminator owner. For eta records this is the Struct head itself.
        rec: u32,
        minor: usize,
        fields: Vec<FieldDecl>,
    },
    Rec {
        first: u32,
        params: usize,
        prefix: usize,
        indices: usize,
    },
    Corec {
        params: usize,
        fields: usize,
    },
    Proj {
        corec: u32,
        target: usize,
        field: usize,
        shape: FieldDecl,
    },
}

impl Arena {
    fn validate_external(&self, ids: &[E], fuel: &mut Fuel) -> Result<()> {
        fuel.charge(ids.len())?;
        self.validate_ids(ids)
    }

    fn validate_fields(&self, fields: &[FieldDecl], fuel: &mut Fuel) -> Result<()> {
        fuel.charge(fields.len())?;
        for field in fields {
            match field {
                FieldDecl::Plain(t) => self.validate_ids(&[*t])?,
                FieldDecl::Rec { tele, indices, .. } => {
                    self.validate_external(tele, fuel)?;
                    self.validate_external(indices, fuel)?;
                }
            }
        }
        Ok(())
    }
    /// Check the entire mutual block atomically and return its absolute ID range.
    pub fn add_ind(&mut self, b: &IndBlock, fuel: u64) -> Result<std::ops::Range<u32>> {
        self.add_ind_metered(b, &mut Fuel::new(fuel))
    }

    pub(crate) fn add_ind_metered(
        &mut self,
        b: &IndBlock,
        fuel: &mut Fuel,
    ) -> Result<std::ops::Range<u32>> {
        self.validate_external(&b.params, fuel)?;
        fuel.charge(b.members.len())?;
        for member in &b.members {
            self.validate_external(&member.indices, fuel)?;
            fuel.charge(member.ctors.len())?;
            for ctor in &member.ctors {
                self.validate_fields(&ctor.fields, fuel)?;
                self.validate_external(&ctor.result_indices, fuel)?;
            }
        }
        self.transaction_metered(b.univ_params, fuel, |c| {
            let start = c.next()?;
            c.ind(b)?;
            Ok(start..c.next()?)
        })
    }
    /// Publish the family, projections and corecursor together on success.
    pub fn add_coind(&mut self, b: &CoIndDecl, fuel: u64) -> Result<std::ops::Range<u32>> {
        self.add_coind_metered(b, &mut Fuel::new(fuel))
    }

    pub(crate) fn add_coind_metered(
        &mut self,
        b: &CoIndDecl,
        fuel: &mut Fuel,
    ) -> Result<std::ops::Range<u32>> {
        self.validate_external(&b.params, fuel)?;
        self.validate_external(&b.indices, fuel)?;
        self.validate_fields(&b.fields, fuel)?;
        self.transaction_metered(b.univ_params, fuel, |c| {
            let start = c.next()?;
            c.coind(b)?;
            Ok(start..c.next()?)
        })
    }
    /// The committed signature, before universe instantiation.
    pub fn decl_type(&self, id: u32) -> Result<E> {
        self.prefix
            .get(id as usize)
            .map(|e| e.ty)
            .ok_or(Error::Unknown(id))
    }
}

impl Checker<'_> {
    fn next(&self) -> Result<u32> {
        self.db.prefix.len().try_into().map_err(|_| Error::Overflow)
    }
    fn push(&mut self, ty: E, kind: Kind) -> Result<()> {
        let i = self.next()?;
        i.checked_add(1).ok_or(Error::Overflow)?;
        self.db.kinds.insert(i, kind);
        self.db.prefix.push(Entry {
            params: self.params,
            ty,
            body: None,
        });
        Ok(())
    }
    pub(super) fn global(&mut self, id: u32, u: u16) -> Result<E> {
        self.f.charge(u as usize)?;
        let ls: Vec<_> = (0..u)
            .map(|p| self.db.intern_level(&L::param(p)))
            .collect::<Result<_>>()?;
        self.db.constant(id, &ls)
    }
    fn shift(&mut self, t: E, n: usize, cut: usize) -> Result<E> {
        self.db.shift_charged(t, word(n)?, word(cut)?, &mut self.f)
    }
    pub(super) fn rebase(&mut self, t: E, depth: usize, insert: usize, at: usize, later: usize) -> Result<E> {
        let t = self.shift(t, insert, at + depth)?;
        self.shift(t, later, depth)
    }
    pub(super) fn variable(&mut self, n: usize) -> Result<E> {
        self.db.var(word(n)?)
    }
    pub(super) fn apply_vars(&mut self, f: E, n: usize, start: usize, len: usize) -> Result<E> {
        (start..start + len).try_fold(f, |f, i| {
            let x = self.variable(n - 1 - i)?;
            self.app(f, x)
        })
    }
    pub(super) fn app(&mut self, f: E, x: E) -> Result<E> {
        self.f.tick()?;
        self.db.make(App, &[f, x])
    }
    fn apply(&mut self, f: E, xs: &[E]) -> Result<E> {
        xs.iter().try_fold(f, |f, &x| self.app(f, x))
    }
    pub(super) fn bind(&mut self, tag: Tag, tele: &[E], body: E) -> Result<E> {
        self.f.charge(tele.len())?;
        tele.iter()
            .rev()
            .try_fold(body, |b, &t| self.db.make(tag, &[t, b]))
    }
    fn pi(&mut self, tele: &[E], body: E) -> Result<E> {
        self.bind(Pi, tele, body)
    }
    fn signature_ty(&mut self, params: &[E], indices: &[E], body: E) -> Result<E> {
        let ty = self.pi(indices, body)?;
        self.pi(params, ty)
    }
}
// Reject oversized generated telescopes before building a deeply nested Pi.
fn width(n: usize) -> Result<()> {
    // Same bound as k1::expr::MAX_DEPTH (private to k1).
    if n > 160 { Err(Error::Depth) } else { Ok(()) }
}
fn id(base: u32, i: usize) -> Result<u32> {
    base.checked_add(i.try_into().map_err(|_| Error::Overflow)?)
        .ok_or(Error::Overflow)
}

impl Checker<'_> {
    // Check all user syntax against the original prefix, even with pending IDs.
    // In particular, a guessed absolute ID cannot smuggle a negative occurrence
    // into a domain, index or opaque argument. No later field may inspect a
    // recursive child in the type of the constructor.
    fn raw(&mut self, e: &E, forbidden: &[usize], depth: usize) -> Result<()> {
        self.f.enter()?;
        let result = self.raw_inner(e, forbidden, depth);
        self.f.leave();
        result
    }
    fn raw_inner(&mut self, e: &E, forbidden: &[usize], depth: usize) -> Result<()> {
        self.f.tick()?;
        let node = self.db.node(*e);
        let i = node.operands[0];
        match node.tag {
            Const if i as usize >= self.base => return Err(Error::InvalidBlock),
            Var if (i as usize)
                .checked_sub(depth)
                .is_some_and(|j| forbidden.contains(&j)) =>
            {
                return Err(Error::InvalidBlock);
            }
            Const => {
                for &l in self.db.arguments(node) {
                    Self::level(self.db, self.params, l, &mut self.f)?;
                }
            }
            Sort | Unit | Empty | SEmpty | Triv => {
                Self::level(self.db, self.params, i, &mut self.f)?;
            }
            _ => {}
        }
        for (j, x) in node.children().enumerate() {
            self.raw(&x, forbidden, depth + node.tag.binds(j) as usize)?;
        }
        Ok(())
    }
    fn raw_fields(&mut self, fields: &[FieldDecl], results: &[E], co: bool) -> Result<()> {
        width(fields.len())?;
        let mut forbidden = vec![];
        for field in fields {
            self.f.tick()?;
            match field {
                FieldDecl::Plain(t) => self.raw(t, &forbidden, 0)?,
                FieldDecl::Rec { tele, indices, .. } => {
                    width(tele.len())?;
                    for (i, t) in tele.iter().enumerate() {
                        self.raw(t, &forbidden, i)?
                    }
                    for t in indices {
                        self.raw(t, &forbidden, tele.len())?
                    }
                }
            }
            if !co {
                for i in &mut forbidden {
                    *i += 1
                }
                if matches!(field, FieldDecl::Rec { .. }) {
                    forbidden.push(0)
                }
            }
        }
        for t in results {
            self.raw(t, &forbidden, 0)?
        }
        Ok(())
    }
    fn signature(&mut self, ty: E, kind: Kind) -> Result<()> {
        self.sort_id(ty)?;
        self.push(ty, kind)
    }
    fn field_ty(&mut self, field: &FieldDecl, base: u32, p: usize, n: usize) -> Result<E> {
        Ok(match field {
            FieldDecl::Plain(t) => *t,
            FieldDecl::Rec {
                member,
                tele,
                indices,
            } => {
                let family = self.global(id(base, *member as usize)?, self.params)?;
                let family = self.apply_vars(family, n + tele.len(), 0, p)?;
                let ty = self.apply(family, indices)?;
                self.pi(tele, ty)?
            }
        })
    }
    fn small(&mut self, ty: &E, sort: &L) -> Result<()> {
        self.f.charge(sort.offsets().len())?;
        if self.sort(*ty)?.is_leq(sort) {
            Ok(())
        } else {
            Err(Error::Level)
        }
    }
    fn extend_ctx(&mut self, tele: &[E]) -> Result<()> {
        for t in tele {
            self.sort_id(*t)?;
            self.ctx.push(*t)
        }
        Ok(())
    }
    // Uniform parameters need only be well formed. Each index domain must
    // be small in the context of those parameters and all preceding indices.
    fn extend_indices(&mut self, indices: &[E], sort: &L) -> Result<()> {
        for t in indices {
            self.small(t, sort)?;
            self.ctx.push(*t)
        }
        Ok(())
    }
    fn ind(&mut self, b: &IndBlock) -> Result<()> {
        width(b.params.len())?;

        let base = self.next()?;
        let p = b.params.len();
        let m = b.members.len();
        let eta_fields = if b.eta {
            let [member] = b.members.as_slice() else { return Err(Error::InvalidBlock) };
            let [ctor] = member.ctors.as_slice() else { return Err(Error::InvalidBlock) };
            width(ctor.fields.len())?;
            if !member.indices.is_empty() || ctor.fields.iter().any(|f| !matches!(f, FieldDecl::Plain(_))) {
                return Err(Error::InvalidBlock);
            }
            Some(ctor.fields.len())
        } else { None };
        if m == 0 || m > 65536 {
            return Err(Error::InvalidBlock);
        }
        for t in &b.params {
            self.raw(t, &[], 0)?
        }
        let count = b.members.iter().map(|d| d.ctors.len()).sum::<usize>();
        width(p + m + count)?;
        self.extend_ctx(&b.params)?;
        for d in &b.members {
            width(d.indices.len())?;
            self.f.tick()?;
            for t in &d.indices {
                self.raw(t, &[], 0)?
            }
            for ctor in &d.ctors {
                self.raw_fields(&ctor.fields, &ctor.result_indices, false)?
            }
            self.extend_indices(&d.indices, &d.sort)?;
            self.ctx.truncate(p);
        }
        // Check closed signatures only after every member passes its bound.
        let params = std::mem::take(&mut self.ctx);
        for d in &b.members {
            self.f.charge(d.sort.offsets().len())?;
            let sort = self.universe(d.sort.clone())?;
            let ty = self.signature_ty(&b.params, &d.indices, sort)?;
            self.signature(ty, eta_fields.map_or(Kind::Ind, |fields| Kind::Struct { params: p, fields }))?;
        }
        let first = id(self.next()?, count)?;
        self.ctx = params;
        let mut constructors = vec![];
        for (i, d) in b.members.iter().enumerate() {
            for ctor in &d.ctors {
                if ctor.result_indices.len() != d.indices.len() {
                    return Err(Error::InvalidBlock);
                }
                let mut fields = vec![];
                for field in &ctor.fields {
                    if let FieldDecl::Rec {
                        member, indices, ..
                    } = field
                    {
                        let dest = b.members.get(*member as usize).ok_or(Error::InvalidBlock)?;
                        if indices.len() != dest.indices.len() {
                            return Err(Error::InvalidBlock);
                        }
                    }
                    let ty = self.field_ty(field, base, p, self.ctx.len())?;
                    self.small(&ty, &d.sort)?;
                    self.ctx.push(ty);
                    fields.push(ty);
                }
                let family = self.global(id(base, i)?, b.univ_params)?;
                let family = self.apply_vars(family, self.ctx.len(), 0, p)?;
                let ty = self.apply(family, &ctor.result_indices)?;
                self.sort_id(ty)?;
                self.ctx.truncate(p);
                let ty = self.signature_ty(&b.params, &fields, ty)?;
                self.push(
                    ty,
                    Kind::Ctor {
                        rec: if b.eta { base } else { id(first, i)? },
                        minor: p + m + constructors.len(),
                        fields: ctor.fields.clone(),
                    },
                )?;
                constructors.push((i, ctor, fields));
            }
        }
        self.ctx.clear();

        if b.eta {
            // Replace the preceding fields simultaneously. Parameters now
            // sit under one extra binder for the projection target.
            let ctor = id(base, 1)?;
            let family = self.global(base, b.univ_params)?;
            let target = self.apply_vars(family, p, 0, p)?;
            let mut actual = (1..=p).rev().map(|i| self.variable(i)).collect::<Result<Vec<_>>>()?;
            let x = self.variable(0)?;
            for (field, &domain) in constructors[0].2.iter().enumerate() {
                let dom = self.db.rewrite(domain, 0, None, &actual, &mut self.f)?;
                let ty = self.signature_ty(&b.params, &[target], dom)?;
                self.signature(ty, Kind::StructProj { ctor, params: p, field })?;
                let proj = self.global(id(first, field)?, b.univ_params)?;
                let proj = self.apply(proj, &actual[..p])?;
                actual.push(self.app(proj, x)?);
            }
            return Ok(());
        }

        // Build each motive in the parameter context, then insert the
        // intervening motives when placing it in the shared telescope.
        self.params = b.univ_params.checked_add(1).ok_or(Error::Overflow)?;
        let mut prefix = b.params.clone();
        let mut targets = vec![];
        for (i, d) in b.members.iter().enumerate() {
            let n = p + d.indices.len();
            let family = self.global(id(base, i)?, b.univ_params)?;
            let target = self.apply_vars(family, n, 0, n)?;
            let sort = self.universe(L::param(b.univ_params))?;
            let motive = self.signature_ty(&d.indices, &[target], sort)?;
            prefix.push(self.shift(motive, i, 0)?);
            targets.push(target);
        }
        for (j, (member, ctor, fields)) in constructors.iter().enumerate() {
            let k = fields.len();
            let mut args = vec![];
            for (r, t) in fields.iter().enumerate() {
                args.push(self.shift(*t, m, r)?)
            }
            for (r, field) in ctor.fields.iter().enumerate() {
                if let FieldDecl::Rec {
                    member,
                    tele,
                    indices,
                } = field
                {
                    // Insert motives before fields, then later fields and
                    // earlier IHs between this field's dependencies and tele.
                    let later = args.len() - r;
                    let mut domains = vec![];
                    for (a, t) in tele.iter().enumerate() {
                        domains.push(self.rebase(*t, a, m, r, later)?)
                    }
                    let n = args.len() + tele.len();
                    let mut ih = self.variable(n + m - 1 - *member as usize)?;
                    for t in indices {
                        let x = self.rebase(*t, tele.len(), m, r, later)?;
                        ih = self.app(ih, x)?;
                    }
                    let child = self.variable(n - 1 - r)?;
                    let child = self.apply_vars(child, n, args.len(), tele.len())?;
                    let body = self.app(ih, child)?;
                    args.push(self.pi(&domains, body)?);
                }
            }
            let n = p + m + args.len();
            let value = self.global(id(base, m + j)?, b.univ_params)?;
            let value = self.apply_vars(value, n, 0, p)?;
            let value = self.apply_vars(value, n, p + m, k)?;
            let mut result = self.variable(args.len() + m - 1 - member)?;
            for t in &ctor.result_indices {
                let x = self.rebase(*t, 0, m, k, args.len() - k)?;
                result = self.app(result, x)?;
            }
            let body = self.app(result, value)?;
            let minor = self.pi(&args, body)?;
            prefix.push(self.shift(minor, j, 0)?);
        }
        self.extend_ctx(&prefix)?;
        for (i, d) in b.members.iter().enumerate() {
            let r = d.indices.len();
            let result = self.variable(r + count + m - i)?;
            let result = self.apply_vars(result, r + 1, 0, r + 1)?;
            let mut tail = vec![];
            for (j, t) in d.indices.iter().chain([&targets[i]]).enumerate() {
                tail.push(self.shift(*t, m + count, j)?)
            }
            let tail = self.pi(&tail, result)?;
            self.sort_id(tail)?;
            let ty = self.pi(&prefix, tail)?;
            self.push(
                ty,
                Kind::Rec {
                    first,
                    params: p,
                    prefix: prefix.len(),
                    indices: r,
                },
            )?;
        }
        self.ctx.clear();
        Ok(())
    }

    fn coind(&mut self, b: &CoIndDecl) -> Result<()> {
        width(b.params.len())?;

        let base = self.next()?;
        let corec = id(base, 1 + b.fields.len())?;
        let p = b.params.len();
        let r = b.indices.len();
        width(r)?;
        let n = p + r;
        for t in b.params.iter().chain(&b.indices) {
            self.raw(t, &[], 0)?
        }
        self.raw_fields(&b.fields, &[], true)?;
        self.extend_ctx(&b.params)?;
        self.extend_indices(&b.indices, &b.sort)?;
        let ctx = std::mem::take(&mut self.ctx);
        self.f.charge(b.sort.offsets().len())?;
        let sort = self.universe(b.sort.clone())?;
        let ty = self.signature_ty(&b.params, &b.indices, sort)?;
        self.signature(ty, Kind::CoInd)?;
        let family = self.global(base, b.univ_params)?;
        let target = self.apply_vars(family, n, 0, n)?;
        self.ctx = ctx;
        for (j, field) in b.fields.iter().enumerate() {
            if let FieldDecl::Rec {
                member, indices, ..
            } = field
                && (*member != 0 || indices.len() != r)
            {
                return Err(Error::InvalidBlock);
            }
            let ty = self.field_ty(field, base, p, n)?;
            self.small(&ty, &b.sort)?;
            let cod = self.shift(ty, 1, 0)?;
            let proj = self.pi(&[target], cod)?;
            let ty = self.signature_ty(&b.params, &b.indices, proj)?;
            self.push(
                ty,
                Kind::Proj {
                    corec,
                    target: n,
                    field: j,
                    shape: field.clone(),
                },
            )?;
        }
        self.ctx.clear();
        self.params = b.univ_params.checked_add(1).ok_or(Error::Overflow)?;
        let mut prefix = b.params.clone();
        let sort = self.universe(L::param(b.univ_params))?;
        prefix.push(self.pi(&b.indices, sort)?);
        // Build (indices, state) once in the context of params and S.
        let mut inputs = vec![];
        for (j, t) in b.indices.iter().enumerate() {
            inputs.push(self.shift(*t, 1, j)?)
        }
        let state = self.variable(r)?;
        inputs.push(self.apply_vars(state, r, 0, r)?);
        for (j, field) in b.fields.iter().enumerate() {
            let cod = match field {
                FieldDecl::Plain(t) => self.rebase(*t, 0, 1, r, 1)?,
                FieldDecl::Rec { tele, indices, .. } => {
                    let mut domains = vec![];
                    for (i, t) in tele.iter().enumerate() {
                        domains.push(self.rebase(*t, i, 1, r, 1)?)
                    }
                    let mut state = self.variable(r + 1 + tele.len())?;
                    for t in indices {
                        let x = self.rebase(*t, tele.len(), 1, r, 1)?;
                        state = self.app(state, x)?
                    }
                    self.pi(&domains, state)?
                }
            };
            let step = self.pi(&inputs, cod)?;
            prefix.push(self.shift(step, j, 0)?);
        }
        let target = self.shift(target, 1, r)?;
        let target = self.shift(target, 1, 0)?;
        let tail = self.pi(&inputs, target)?;
        let tail = self.shift(tail, b.fields.len(), 0)?;
        let ty = self.pi(&prefix, tail)?;
        self.signature(
            ty,
            Kind::Corec {
                params: p,
                fields: b.fields.len(),
            },
        )
    }
}

impl Checker<'_> {
    // Only a saturated eliminator forces its target. Leave any extra
    // applications on the caller's stack.
    pub(super) fn iota(&mut self, elim: Node, args: &[E], mut h: E) -> Result<Option<(E, usize)>> {
        let id = elim.operands[0];
        let pos = match self.db.kinds.get(&id) {
            Some(Kind::Rec {
                prefix, indices, ..
            }) => prefix + indices,
            Some(Kind::StructProj { params: target, .. }) | Some(Kind::Proj { target, .. }) => *target,
            _ => return Ok(None),
        };
        let mut values = vec![];
        while let Ok([f, x, ..]) = self.expect(h, App) {
            self.f.tick()?;
            values.push(x);
            h = f;
        }
        values.reverse();
        let head = self.db.node(h);
        if head.tag != Const {
            return Ok(None);
        }
        let i = head.operands[0];
        let value = match (self.db.kinds.get(&id), self.db.kinds.get(&i)) {
            (Some(&Kind::StructProj { ctor, params, field }), _) if ctor == i => values[params + field],
            (
                Some(&Kind::Proj {
                    corec,
                    field,
                    ref shape,
                    ..
                }),
                Some(&Kind::Corec { params, fields }),
            ) if corec == i => {
                // pos counts parameters and indices. Corec also takes the
                // state family, one step per field and an initial state.
                if values.len() != pos + fields + 2 {
                    return Ok(None);
                }
                let shape = shape.clone();
                let prefix = params + 1 + fields;
                let step = self.apply(values[params + 1 + field], &values[prefix..])?;
                if let FieldDecl::Rec { tele, indices, .. } = shape {
                    let mut actual = values[..params].to_vec();
                    actual.extend_from_slice(&values[prefix..values.len() - 1]);
                    let builder = self.apply(h, &values[..prefix])?;
                    self.recursive(&tele, &indices, &actual, elim, builder, step)?
                } else {
                    step
                }
            }
            (
                Some(&Kind::Rec {
                    first,
                    params,
                    prefix,
                    ..
                }),
                Some(&Kind::Ctor {
                    rec,
                    minor,
                    ref fields,
                }),
            ) if rec == id => {
                if values.len() != params + fields.len() {
                    return Ok(None);
                }
                let fields = fields.clone();
                let mut result = self.apply(args[minor], &values[params..])?;
                for (j, field) in fields.iter().enumerate() {
                    if let FieldDecl::Rec {
                        member,
                        tele,
                        indices,
                    } = field
                    {
                        self.f.charge(self.db.arguments(elim).len())?;
                        let ls = self.db.arguments(elim).to_vec();
                        let rec =
                            self.db
                                .push(Const, [first + u32::from(*member), 0, 0, 0], &ls)?;
                        let builder = self.apply(rec, &args[..prefix])?;
                        let before = params + j;
                        let ih = self.recursive(
                            tele,
                            indices,
                            &values[..before],
                            head,
                            builder,
                            values[before],
                        )?;
                        result = self.app(result, ih)?;
                    }
                }
                result
            }
            _ => return Ok(None),
        };
        Ok(Some((value, pos + 1)))
    }

    // λ xs. builder (indices xs) (child xs). Substitute all outer
    // arguments simultaneously so open actual arguments cannot capture.
    fn recursive(
        &mut self,
        tele: &[E],
        indices: &[E],
        actual: &[E],
        head: Node,
        builder: E,
        child: E,
    ) -> Result<E> {
        let levels = self
            .db
            .arguments(head)
            .iter()
            .map(|&l| Self::level(self.db, self.params, l, &mut self.f).cloned())
            .collect::<Result<Vec<_>>>()?;
        let mut memo = HashMap::new();
        let mut replace = |c: &mut Self, t: E, cut: usize| {
            let t = c.instantiate(t, &levels, &mut memo)?;
            c.db.rewrite(t, word(cut)?, None, actual, &mut c.f)
        };
        let n = tele.len();
        let mut domains = vec![];
        for (j, &t) in tele.iter().enumerate() {
            domains.push(replace(self, t, j)?);
        }
        let mut body = self.shift(builder, n, 0)?;
        for &t in indices {
            let x = replace(self, t, n)?;
            body = self.app(body, x)?;
        }
        let child = self.shift(child, n, 0)?;
        let value = self.apply_vars(child, n, 0, n)?;
        let body = self.app(body, value)?;
        self.bind(Lam, &domains, body)
    }
}
