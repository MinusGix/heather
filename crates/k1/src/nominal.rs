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
    pub params: Vec<Expr>,
    pub members: Vec<IndDecl>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndDecl {
    pub indices: Vec<Expr>,
    pub sort: L,
    pub ctors: Vec<CtorDecl>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CtorDecl {
    pub fields: Vec<FieldDecl>,
    pub result_indices: Vec<Expr>,
}
/// Recursion is only expressible as a final codomain with uniform parameters.
/// Ordinary expressions may mention only globals preceding this block.
/// Constructor fields see parameters and preceding fields, result indices see
/// all fields. Neither may depend on recursive children. In a recursive field,
/// `indices` also sees `tele`, and `member` is relative to this block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FieldDecl {
    Plain(Expr),
    Rec {
        member: u16,
        tele: Vec<Expr>,
        indices: Vec<Expr>,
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
    pub params: Vec<Expr>,
    pub indices: Vec<Expr>,
    pub sort: L,
    /// Independent observations in the parameter + index context. Rec uses member 0.
    pub fields: Vec<FieldDecl>,
}

/// Variables for a contiguous slice of a context of length n.
fn vars(n: usize, start: usize, len: usize) -> impl Iterator<Item = Expr> {
    (start..start + len).map(move |i| var(n - 1 - i))
}
pub(super) fn bind(tele: &[Expr], body: Expr, lambda: bool) -> Expr {
    let ctor = if lambda { Lam } else { Pi };
    tele.iter()
        .rev()
        .fold(body, |b, t| ctor(t.clone(), b).expr())
}
fn pi(tele: &[Expr], body: Expr) -> Expr {
    bind(tele, body, false)
}
fn head(id: u32, u: u16) -> Expr {
    Const(id, (0..u).map(L::param).collect()).expr()
}
// Reject oversized generated telescopes before building a deeply nested Pi.
fn width(n: usize) -> Result<()> {
    if n > nesting::limit() {
        Err(Error::Depth)
    } else {
        Ok(())
    }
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
    fn raw(&mut self, e: &Expr, forbidden: &[usize], depth: usize) -> Result<()> {
        self.f.enter()?;
        let result = self.raw_inner(e, forbidden, depth);
        self.f.leave();
        result
    }
    fn raw_inner(&mut self, e: &Expr, forbidden: &[usize], depth: usize) -> Result<()> {
        self.f.tick()?;
        match &**e {
            Const(i, _) if *i as usize >= self.env.len() => return Err(Error::InvalidBlock),
            Var(i)
                if (*i as usize)
                    .checked_sub(depth)
                    .is_some_and(|j| forbidden.contains(&j)) =>
            {
                return Err(Error::InvalidBlock);
            }
            _ => {}
        }
        let u = self.universes;
        e.map(
            self,
            |c, a, d| {
                c.raw(a, forbidden, depth + d as usize)?;
                Ok(a.clone())
            },
            |_, l| {
                l.validate(u)?;
                Ok(l.clone())
            },
        )?;
        Ok(())
    }
    fn raw_fields(&mut self, fields: &[FieldDecl], results: &[Expr], co: bool) -> Result<()> {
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
    fn signature(&mut self, ty: Expr, kind: Kind) -> Result<()> {
        self.sort(&ty)?;
        self.push(ty, kind)
    }
    fn field_ty(&self, field: &FieldDecl, base: u32, p: usize, n: usize) -> Result<Expr> {
        Ok(match field {
            FieldDecl::Plain(t) => t.clone(),
            FieldDecl::Rec {
                member,
                tele,
                indices,
            } => {
                let family = head(id(base, *member as usize)?, self.universes);
                pi(
                    tele,
                    family
                        .apps(vars(n + tele.len(), 0, p))
                        .apps(indices.clone()),
                )
            }
        })
    }
    fn small(&mut self, ty: &Expr, sort: &L) -> Result<()> {
        if self.sort(ty)?.is_leq(sort) {
            Ok(())
        } else {
            Err(Error::Level)
        }
    }
    fn extend_ctx(&mut self, tele: &[Expr]) -> Result<()> {
        for t in tele {
            self.sort(t)?;
            self.ctx.push(t.clone())
        }
        Ok(())
    }
    // Uniform parameters need only be well formed. Each index domain must
    // be small in the context of those parameters and all preceding indices.
    fn extend_indices(&mut self, indices: &[Expr], sort: &L) -> Result<()> {
        for t in indices {
            self.small(t, sort)?;
            self.ctx.push(t.clone())
        }
        Ok(())
    }
    pub(super) fn ind(&mut self, b: &IndBlock) -> Result<()> {
        width(b.params.len())?;
        self.universes = b.univ_params;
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
            self.signature(
                pi(&b.params, pi(&d.indices, Sort(d.sort.clone()).expr())),
                Kind::Ind,
            )?;
        }
        let first = id(self.next()?, count)?;
        self.ctx = params;
        let mut constructors = vec![];
        // No constructor mentions another one, so they are checked without each other.
        let mut checked = vec![];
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
                    self.ctx.push(ty.clone());
                    fields.push(ty);
                }
                let ty = head(id(base, i)?, b.univ_params)
                    .apps(vars(self.ctx.len(), 0, p))
                    .apps(ctor.result_indices.clone());
                self.sort(&ty)?;
                self.ctx.truncate(p);
                checked.push((
                    pi(&b.params, pi(&fields, ty)),
                    Kind::Ctor {
                        rec: if b.eta { base } else { id(first, i)? },
                        minor: p + m + constructors.len(),
                        fields: ctor.fields.clone(),
                    },
                ));
                constructors.push((i, ctor, fields));
            }
        }
        for (ty, kind) in checked { self.push(ty, kind)? }
        self.ctx.clear();

        if let Some(fields) = eta_fields {
            // η starts here, when the constructor is there.
            self.pending[base as usize - self.env.len()].kind = Kind::Struct { params: p, fields };
            // Replace the preceding fields simultaneously. Parameters now
            // sit under one extra binder for the projection target.
            let ctor = id(base, 1)?;
            let target = head(base, b.univ_params).apps(vars(p, 0, p));
            let mut projections = vec![];
            for (field, domain) in constructors[0].2.iter().enumerate() {
                let dom = self.f.replace(domain, &projections, 1, 0)?;
                let ty = pi(&b.params, Pi(target.clone(), dom).expr());
                self.signature(ty, Kind::StructProj { ctor, params: p, field })?;
                projections.push(head(id(first, field)?, b.univ_params).apps(vars(p + 1, 0, p + 1)));
            }
            return Ok(());
        }

        // Build each motive in the parameter context, then insert the
        // intervening motives when placing it in the shared telescope.
        self.universes = b.univ_params.checked_add(1).ok_or(Error::Overflow)?;
        let mut prefix = b.params.clone();
        let mut targets = vec![];
        for (i, d) in b.members.iter().enumerate() {
            let n = p + d.indices.len();
            let target = head(id(base, i)?, b.univ_params).apps(vars(n, 0, n));
            let motive = pi(
                &d.indices,
                Pi(target.clone(), Sort(L::param(b.univ_params)).expr()).expr(),
            );
            prefix.push(self.f.shift(&motive, i, 0)?);
            targets.push(target);
        }
        for (j, (member, ctor, fields)) in constructors.iter().enumerate() {
            let k = fields.len();
            let mut args = vec![];
            for (r, t) in fields.iter().enumerate() {
                args.push(self.f.shift(t, m, r)?)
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
                    let mut rebase = |t: &Expr, depth| {
                        let t = self.f.shift(t, m, r + depth)?;
                        self.f.shift(&t, later, depth)
                    };
                    let mut domains = vec![];
                    for (a, t) in tele.iter().enumerate() {
                        domains.push(rebase(t, a)?)
                    }
                    let n = args.len() + tele.len();
                    let mut ih = var(n + m - 1 - *member as usize);
                    for t in indices {
                        ih = ih.app(rebase(t, tele.len())?)
                    }
                    let child = var(n - 1 - r).apps(vars(n, args.len(), tele.len()));
                    args.push(pi(&domains, ih.app(child)));
                }
            }
            let n = p + m + args.len();
            let value = head(id(base, m + j)?, b.univ_params)
                .apps(vars(n, 0, p))
                .apps(vars(n, p + m, k));
            let mut result = var(args.len() + m - 1 - member);
            for t in &ctor.result_indices {
                let t = self.f.shift(t, m, k)?;
                result = result.app(self.f.shift(&t, args.len() - k, 0)?);
            }
            let minor = pi(&args, result.app(value));
            prefix.push(self.f.shift(&minor, j, 0)?);
        }
        self.extend_ctx(&prefix)?;
        for (i, d) in b.members.iter().enumerate() {
            let r = d.indices.len();
            let result = var(r + 1 + count + m - 1 - i).apps(vars(r + 1, 0, r + 1));
            let mut tail = vec![];
            for (j, t) in d.indices.iter().chain([&targets[i]]).enumerate() {
                tail.push(self.f.shift(t, m + count, j)?)
            }
            let tail = pi(&tail, result);
            self.sort(&tail)?;
            self.push(
                pi(&prefix, tail),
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

    pub(super) fn coind(&mut self, b: &CoIndDecl) -> Result<()> {
        width(b.params.len())?;
        self.universes = b.univ_params;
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
        self.signature(
            pi(&b.params, pi(&b.indices, Sort(b.sort.clone()).expr())),
            Kind::CoInd,
        )?;
        let target = head(base, b.univ_params).apps(vars(n, 0, n));
        self.ctx = ctx;
        // No projection's type mentions another one, so they are checked without each other.
        let mut checked = vec![];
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
            let proj = Pi(target.clone(), self.f.shift(&ty, 1, 0)?).expr();
            checked.push((
                pi(&b.params, pi(&b.indices, proj)),
                Kind::Proj {
                    corec,
                    target: n,
                    field: j,
                    shape: field.clone(),
                },
            ));
        }
        for (ty, kind) in checked { self.push(ty, kind)? }
        self.ctx.clear();
        self.universes = b.univ_params.checked_add(1).ok_or(Error::Overflow)?;
        let mut prefix = b.params.clone();
        prefix.push(pi(&b.indices, Sort(L::param(b.univ_params)).expr()));
        // Build (indices, state) once in the context of params and S.
        let mut inputs = vec![];
        for (j, t) in b.indices.iter().enumerate() {
            inputs.push(self.f.shift(t, 1, j)?)
        }
        inputs.push(var(r).apps(vars(r, 0, r)));
        for (j, field) in b.fields.iter().enumerate() {
            let mut insert = |t: &Expr, d| {
                let t = self.f.shift(t, 1, r + d)?;
                self.f.shift(&t, 1, d)
            };
            let cod = match field {
                FieldDecl::Plain(t) => insert(t, 0)?,
                FieldDecl::Rec { tele, indices, .. } => {
                    let mut domains = vec![];
                    for (i, t) in tele.iter().enumerate() {
                        domains.push(insert(t, i)?)
                    }
                    let mut state = var(r + 1 + tele.len());
                    for t in indices {
                        state = state.app(insert(t, tele.len())?)
                    }
                    pi(&domains, state)
                }
            };
            prefix.push(self.f.shift(&pi(&inputs, cod), j, 0)?);
        }
        let target = self.f.shift(&target, 1, r)?;
        let tail = pi(&inputs, self.f.shift(&target, 1, 0)?);
        let tail = self.f.shift(&tail, b.fields.len(), 0)?;
        self.signature(
            pi(&prefix, tail),
            Kind::Corec {
                params: p,
                fields: b.fields.len(),
            },
        )
    }
}
