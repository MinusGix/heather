#![forbid(unsafe_code)]
#![doc = include_str!("../README.md")]
mod term;
use heather_k1::{Decl, Env, Expr, FieldDecl, IndBlock, Kind, LevelExpr as L, Node, wire};
use k1_arena::{Arena, Tag, check};
use term::*;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Kernel(heather_k1::Error),
    NotInductive(u32),
    Mutual,
    Indexed,
    Parameters,
    FunctionField,
    DependentField,
    UnsupportedField,
    NotStruct,
    TooLarge,
}
impl From<heather_k1::Error> for Error {
    fn from(e: heather_k1::Error) -> Self {
        Self::Kernel(e)
    }
}
type Result<T> = std::result::Result<T, Error>;

/// FNV-1a over K1 v2 with normalized expression sharing. Like K1DB,
/// compare the full interface on a hit, and scope IDs to the same imports.
pub fn target_type_hash(block: &IndBlock) -> Result<u64> {
    let mut b = block.clone();
    let mut arena = Arena::new(true);
    let mut canonical = |e: &mut Expr| -> Result<()> {
        let key = arena.import(e)?;
        *e = arena.export(key)?;
        Ok(())
    };
    for p in &mut b.params {
        canonical(p)?;
    }
    for member in &mut b.members {
        for i in &mut member.indices {
            canonical(i)?;
        }
        for ctor in &mut member.ctors {
            for f in &mut ctor.fields {
                match f {
                    FieldDecl::Plain(e) => canonical(e)?,
                    FieldDecl::Rec { tele, indices, .. } => {
                        for e in tele.iter_mut().chain(indices) {
                            canonical(e)?;
                        }
                    }
                }
            }
            for i in &mut ctor.result_indices {
                canonical(i)?;
            }
        }
    }
    Ok(wire::encode(&[Decl::IndBlock(b)])?
        .iter()
        .fold(0xcbf29ce484222325, |h, &b| {
            (h ^ u64::from(b)).wrapping_mul(0x100000001b3)
        }))
}

struct Field {
    ty: T,
    level: L,
    comparison: Comparison,
}
enum Comparison {
    Recursive,
    Known(T),
    Unused,
}
struct Shape {
    eta: bool,
    ty: T,
    level: L,
    high: L,
    // None denotes the kernel's built-in Nat.
    nominal: Option<(u32, Vec<L>, Vec<T>)>,
    fields: Vec<Vec<Field>>,
}
struct Target {
    shape: Shape,
    args: Tele,
    universes: u16,
}
struct Family<'a> {
    eta: bool,
    id: u32,
    universes: u16,
    domains: &'a [Expr],
    level: &'a L,
}

impl Target {
    fn read(env: &Env, i: u32, ext: bool, depth: usize, budget: &mut usize) -> Result<Self> {
        if depth > 4 {
            return Err(Error::TooLarge);
        }
        let entry = env.decl(i)?;
        let (eta, end, params) = match entry.kind {
            Kind::Struct { params, .. } => (true, i + 2, params),
            Kind::Ind => {
                let mut rec = i + 1;
                while matches!(env.decl(rec)?.kind, Kind::Ctor { .. }) {
                    rec += 1;
                }
                let Kind::Rec { first, params, prefix, indices } = env.decl(rec)?.kind else {
                    return Err(Error::Mutual);
                };
                let count = (rec - i - 1) as usize;
                if first != rec || prefix != params + 1 + count {
                    return Err(Error::Mutual);
                }
                if indices != 0 { return Err(Error::Indexed); }
                (false, rec, params)
            }
            _ => return Err(Error::NotInductive(i)),
        };
        if params > 8 { return Err(Error::Parameters) }
        let mut domains = Vec::with_capacity(params);
        let mut result = &entry.ty;
        for _ in 0..params {
            let Node::Pi(dom, cod) = &**result else { return Err(Error::Parameters) };
            domains.push(dom.clone());
            result = cod;
        }
        let Node::Sort(level) = &**result else { return Err(Error::Indexed) };
        let rows = (i + 1..end).map(|c| {
            let Kind::Ctor { fields, .. } = &env.decl(c)?.kind else { return Err(Error::Mutual) };
            Ok(fields.as_slice())
        });
        let family = Family { eta, id: i, universes: entry.univ_params, domains: &domains, level };
        Self::build(family, rows, Some(env), ext, depth, budget)
    }

    fn build<'a>(
        family: Family<'_>,
        rows: impl ExactSizeIterator<Item = Result<&'a [FieldDecl]>>,
        env: Option<&Env>, ext: bool, depth: usize, budget: &mut usize,
    ) -> Result<Self> {
        let Family { eta, id: i, universes, domains, level } = family;
        let count = rows.len();
        let rec = i.checked_add(1).and_then(|n| n.checked_add(count.try_into().ok()?))
            .ok_or(Error::TooLarge)?;
        if ext && count != 1 {
            return Err(Error::NotStruct);
        }
        if domains.len() > 8 {
            return Err(Error::Parameters);
        }
        // The two case splits are quadratic, with one discriminator per row.
        let cost = count.checked_mul(count).and_then(|n| n.checked_add(1))
            .ok_or(Error::TooLarge)?;
        *budget = budget.checked_sub(cost).ok_or(Error::TooLarge)?;
        let levels: Vec<_> = (0..universes).map(L::param).collect();
        let mut args = Tele::default();
        let mut actual = vec![];
        let mut parameters = vec![];
        for dom in domains {
            let Node::Sort(u) = &**dom else {
                return Err(Error::Parameters);
            };
            let a = args.push(&atom(dom.clone()));
            actual.push(a.clone());
            let cmp = (!ext).then(|| args.push(&dec_eq(&a)));
            parameters.push((a, u.clone(), cmp));
        }
        let high = level.max(&L::constant(1));
        let ty = global(i, levels.clone()).apps(&actual);
        let mut fields = vec![];
        for row in rows {
            let fs = row?;
            if fs.len() > 16 {
                return Err(Error::TooLarge);
            }
            let mut row = vec![];
            for (j, f) in fs.iter().enumerate() {
                let field = match f {
                    FieldDecl::Rec { tele, .. } => {
                        if !tele.is_empty() {
                            return Err(Error::FunctionField);
                        }
                        if ext {
                            return Err(Error::NotStruct);
                        }
                        Field {
                            ty: ty.clone(),
                            level: level.clone(),
                            comparison: Comparison::Recursive,
                        }
                    }
                    FieldDecl::Plain(e) => match &**e {
                        Node::Pi(..) => return Err(Error::FunctionField),
                        Node::Var(k) if *k as usize >= j => {
                            let (a, u, cmp) = parameters
                                .iter()
                                .rev()
                                .nth(*k as usize - j)
                                .ok_or(Error::DependentField)?;
                            Field {
                                ty: a.clone(),
                                level: u.clone(),
                                comparison: cmp
                                    .clone()
                                    .map_or(Comparison::Unused, Comparison::Known),
                            }
                        }
                        _ if e.loose_bvars() != 0 => return Err(Error::DependentField),
                        Node::Nat => Field {
                            ty: atom(e.clone()),
                            level: L::zero(),
                            comparison: if ext { Comparison::Unused }
                                else { Comparison::Known(Shape::nat().compare()) },
                        },
                        _ if ext => {
                            let env = env.ok_or(Error::UnsupportedField)?;
                            let head = env.whnf(universes, e, 100_000)?;
                            if matches!(&*head, Node::Pi(..)) {
                                return Err(Error::FunctionField);
                            }
                            let sort = env.infer(universes, e, 100_000)?;
                            let sort = env.whnf(universes, &sort, 100_000)?;
                            let Node::Sort(u) = &*sort else {
                                return Err(Error::UnsupportedField);
                            };
                            Field {
                                ty: atom(e.clone()),
                                level: u.clone(),
                                comparison: Comparison::Unused,
                            }
                        }
                        _ => {
                            let env = env.ok_or(Error::UnsupportedField)?;
                            // Closed aliases may unfold to a supported carrier. Keep
                            // the declared type for projections and path motives.
                            let head = env.whnf(universes, e, 100_000)?;
                            let inner = match &*head {
                                Node::Pi(..) => return Err(Error::FunctionField),
                                Node::Nat => Shape::nat(),
                                Node::Const(k, ls)
                                    if ls.is_empty() && matches!(env.decl(*k)?.kind, Kind::Ind | Kind::Struct { .. }) =>
                                {
                                    let target = Self::read(env, *k, false, depth + 1, budget)?;
                                    if target.universes != 0
                                        || !matches!(&*env.decl(*k)?.ty, Node::Sort(_))
                                    {
                                        return Err(Error::UnsupportedField);
                                    }
                                    target.shape
                                }
                                _ => return Err(Error::UnsupportedField),
                            };
                            Field {
                                ty: atom(e.clone()),
                                level: inner.level.clone(),
                                comparison: Comparison::Known(inner.compare()),
                            }
                        }
                    },
                };
                row.push(field);
            }
            fields.push(row);
        }
        Ok(Self {
            shape: Shape {
                eta, ty,
                level: level.clone(),
                high,
                nominal: Some((rec, levels, actual)),
                fields,
            },
            args,
            universes,
        })
    }
    fn terms(&self, ext: bool) -> (T, T) {
        let (ty, body) = if ext {
            ext_terms(self)
        } else {
            (dec_eq(&self.shape.ty), self.shape.compare())
        };
        (self.args.pi(ty), self.args.lam(body))
    }

    fn checked(&self, env: &Env, ext: bool) -> Result<Decl> {
        let mut arena = Arena::new(true);
        let (ty, body) = self.terms(ext);
        let decl = Decl::Def {
            univ_params: self.universes,
            ty: ty.emit(&mut arena)?,
            body: body.emit(&mut arena)?,
            reducible: !ext,
        };
        env.check_decl(&decl, 100_000_000)?;
        Ok(decl)
    }
}

/// Return one transparent decision procedure, leaving the prefix unchanged.
pub fn derive_decidable_eq(env: &Env, ind_id: u32) -> Result<Decl> {
    Target::read(env, ind_id, false, 0, &mut 4096)?.checked(env, false)
}
/// Return one opaque theorem with projections inlined into its type.
pub fn derive_ext(env: &Env, ind_id: u32) -> Result<Decl> {
    Target::read(env, ind_id, true, 0, &mut 4096)?.checked(env, true)
}

/// A checked family in the destination arena. Supply the corresponding reference
/// prefix only for closed fields requiring reduction or type inference.
pub struct ArenaTarget<'a> {
    pub id: u32,
    pub block: &'a IndBlock,
    pub prefix: Option<&'a Env>,
}

/// Publish a transparent decision procedure and return its slot and roots.
pub fn derive_decidable_eq_arena(db: &mut Arena, target: ArenaTarget<'_>, fuel: u64)
    -> Result<(u32, check::Decl)>
{
    publish(db, target, false, fuel)
}

/// Publish an opaque extensionality theorem and return its slot and roots.
pub fn derive_ext_arena(db: &mut Arena, target: ArenaTarget<'_>, fuel: u64)
    -> Result<(u32, check::Decl)>
{
    publish(db, target, true, fuel)
}

fn publish(db: &mut Arena, target: ArenaTarget<'_>, ext: bool, fuel: u64)
    -> Result<(u32, check::Decl)>
{
    let ArenaTarget { id, block, prefix } = target;
    db.decl_type(id)?;
    let [member] = block.members.as_slice() else { return Err(Error::Mutual) };
    if !member.indices.is_empty() { return Err(Error::Indexed) }
    let rows = member.ctors.iter().map(|c| Ok(c.fields.as_slice()));
    let family = Family {
        eta: block.eta, id, universes: block.univ_params, domains: &block.params, level: &member.sort,
    };
    let t = Target::build(family, rows, prefix, ext, 0, &mut 4096)?;
    let (ty, body) = t.terms(ext);
    let cp = db.checkpoint();
    let roots = ty.emit_id(db).and_then(|ty| Ok((ty, body.emit_id(db)?)));
    let (ty, body) = match roots {
        Ok(pair) => pair,
        Err(e) => {
            db.rewind(cp)?;
            return Err(e.into());
        }
    };
    let decl = if ext { check::Decl::Theorem(ty, body) } else { check::Decl::Def(ty, body) };
    let slot = db.add_checked(cp, t.universes, decl, fuel)?;
    Ok((slot, decl))
}

fn ext_terms(t: &Target) -> (T, T) {
    let s = &t.shape;
    let ty = pi(&s.ty, |x| s.ext_goal(x));
    let body = lam(&s.ty, |x| {
        s.cases(
            x,
            &s.level,
            |a| s.ext_goal(a),
            |_, a, xs, _| {
                lam(&s.ty, |y| {
                    s.cases(
                        y,
                        &s.level,
                        |b| s.ext_fields(a, b),
                        |_, _, ys, _| {
                            let mut proofs = Tele::default();
                            let paths = s.fields[0]
                                .iter()
                                .enumerate()
                                .map(|(j, f)| proofs.push(&id(&f.ty, &xs[j], &ys[j])))
                                .collect::<Vec<_>>();
                            proofs.lam(s.congruence(0, xs, ys, &paths))
                        },
                    )
                })
            },
        )
    });
    (ty, body)
}

fn sort(u: &L) -> T {
    atom(Node::Sort(u.clone()).expr())
}
fn empty() -> T {
    atom(Node::Empty(L::zero()).expr())
}
fn neg(p: &T) -> T {
    pi(p, |_| empty())
}
fn decision(p: &T) -> T {
    pi(&sort(&L::zero()), |r| {
        pi(&pi(p, |_| r.clone()), |_| {
            pi(&pi(&neg(p), |_| r.clone()), |_| r.clone())
        })
    })
}
fn dec_eq(ty: &T) -> T {
    pi(ty, |x| pi(ty, |y| decision(&id(ty, x, y))))
}

impl Shape {
    fn nat() -> Self {
        let ty = atom(Node::Nat.expr());
        Self {
            ty: ty.clone(),
            level: L::zero(),
            high: L::constant(1),
            eta: false, nominal: None,
            fields: vec![
                vec![],
                vec![Field {
                    ty,
                    level: L::zero(),
                    comparison: Comparison::Recursive,
                }],
            ],
        }
    }
    fn ctor(&self, i: usize, xs: &[T]) -> T {
        match &self.nominal {
            Some((rec, ls, args)) => global(rec - self.fields.len() as u32 + i as u32, ls.clone())
                .apps(args)
                .apps(xs),
            None if i == 0 => atom(Node::Zero.expr()),
            None => node(Tag::Succ, &[&xs[0]]),
        }
    }
    // K1 minors take all fields, then the IHs for recursive fields in order.
    fn cases(
        &self,
        x: &T,
        u: &L,
        motive: impl Fn(&T) -> T,
        branch: impl Fn(usize, &T, &[T], &[T]) -> T,
    ) -> T {
        let m = lam(&self.ty, |z| motive(z));
        let minors = self
            .fields
            .iter()
            .enumerate()
            .map(|(i, fs)| {
                let mut tele = Tele::default();
                let xs = fs.iter().map(|f| tele.push(&f.ty)).collect::<Vec<_>>();
                let comparisons = fs
                    .iter()
                    .zip(&xs)
                    .filter_map(|(f, v)| match &f.comparison {
                        Comparison::Recursive => Some(tele.push(&motive(v))),
                        Comparison::Known(cmp) => Some(cmp.app(v)),
                        Comparison::Unused => None,
                    })
                    .collect::<Vec<_>>();
                tele.lam(branch(i, &self.ctor(i, &xs), &xs, &comparisons))
            })
            .collect::<Vec<_>>();
        match &self.nominal {
            Some((first, levels, args)) if self.eta => {
                let mut result = minors[0].clone();
                for j in 0..self.fields[0].len() {
                    result = result.app(&global(first + j as u32, levels.clone()).apps(args).app(x));
                }
                result
            }
            Some((rec, levels, args)) => {
                let mut ls = levels.clone();
                ls.push(u.clone());
                global(*rec, ls).apps(args).app(&m).apps(&minors).app(x)
            }
            None => node(Tag::ElimNat, &[&m, &minors[0], &minors[1], x]),
        }
    }
    fn project(&self, x: &T, i: usize, j: usize, default: Option<&T>) -> T {
        let f = &self.fields[i][j];
        self.cases(
            x,
            &f.level,
            |_| f.ty.clone(),
            |k, _, xs, _| {
                if k != i
                    && let Some(d) = default
                {
                    return d.clone();
                }
                xs[j].clone()
            },
        )
    }
    fn ext_goal(&self, x: &T) -> T {
        pi(&self.ty, |y| self.ext_fields(x, y))
    }
    fn ext_fields(&self, x: &T, y: &T) -> T {
        let mut tele = Tele::default();
        for (j, f) in self.fields[0].iter().enumerate() {
            tele.push(&id(
                &f.ty,
                &self.project(x, 0, j, None),
                &self.project(y, 0, j, None),
            ));
        }
        tele.pi(id(&self.ty, x, y))
    }
    fn congruence(&self, i: usize, xs: &[T], ys: &[T], paths: &[T]) -> T {
        let a = self.ctor(i, xs);
        let mut proof = refl(&self.ty, &a);
        let mut args = xs.to_vec();
        for (j, path) in paths.iter().enumerate() {
            proof = transport(&self.fields[i][j].ty, &xs[j], path, &proof, |z| {
                args[j] = z.clone();
                id(&self.ty, &a, &self.ctor(i, &args))
            });
            args[j] = ys[j].clone();
        }
        proof
    }
    fn goal(&self, a: &T) -> T {
        pi(&self.ty, |b| decision(&id(&self.ty, a, b)))
    }

    fn discriminator(&self, i: usize) -> T {
        lam(&self.ty, |z| {
            self.cases(
                z,
                &L::constant(1),
                |_| sort(&L::zero()),
                |c, _, _, _| {
                    if c == i {
                        atom(Node::Unit(L::zero()).expr())
                    } else {
                        empty()
                    }
                },
            )
        })
    }
    fn compare(&self) -> T {
        lam(&self.ty, |x| {
            self.cases(
                x,
                &self.high,
                |a| self.goal(a),
                |i, a, xs, tests| {
                    let tag = self.discriminator(i);
                    lam(&self.ty, |y| {
                        self.cases(
                            y,
                            &self.high,
                            |b| decision(&id(&self.ty, a, b)),
                            |k, b, ys, _| {
                                let p = id(&self.ty, a, b);
                                let mut tele = Tele::default();
                                let r = tele.push(&sort(&L::zero()));
                                let yes = tele.push(&pi(&p, |_| r.clone()));
                                let no = tele.push(&pi(&neg(&p), |_| r.clone()));
                                if i != k {
                                    // Transport unit into the empty fiber of a different constructor.
                                    let refute = lam(&p, |path| {
                                        transport(
                                            &self.ty,
                                            a,
                                            path,
                                            &atom(Node::Triv(L::zero()).expr()),
                                            |z| tag.app(z),
                                        )
                                    });
                                    return tele.lam(no.app(&refute));
                                }
                                let arms = Arms { r, yes, no };
                                tele.lam(self.same_constructor(i, xs, ys, tests, &arms))
                            },
                        )
                    })
                },
            )
        })
    }
    // A failed field refutes whole-value equality by projecting a hypothetical path.
    fn same_constructor(&self, i: usize, xs: &[T], ys: &[T], tests: &[T], arms: &Arms) -> T {
        let a = self.ctor(i, xs);
        let p = id(&self.ty, &a, &self.ctor(i, ys));
        let mut steps = vec![];
        let mut paths = vec![];
        for (j, (f, test)) in self.fields[i].iter().zip(tests).enumerate() {
            let q = id(&f.ty, &xs[j], &ys[j]);
            let mut ok = Tele::default();
            paths.push(ok.push(&q));
            let reject = lam(&neg(&q), |neq| {
                arms.no.app(&lam(&p, |path| {
                    let projected = transport(&self.ty, &a, path, &refl(&f.ty, &xs[j]), |z| {
                        id(&f.ty, &xs[j], &self.project(z, i, j, Some(&xs[j])))
                    });
                    neq.app(&projected)
                }))
            });
            steps.push((test.app(&ys[j]).app(&arms.r), ok, reject));
        }
        let success = arms.yes.app(&self.congruence(i, xs, ys, &paths));
        steps
            .into_iter()
            .rev()
            .fold(success, |rest, (test, ok, reject)| {
                test.app(&ok.lam(rest)).app(&reject)
            })
    }
}

struct Arms {
    r: T,
    yes: T,
    no: T,
}
