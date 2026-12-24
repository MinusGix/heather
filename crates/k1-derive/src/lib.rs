#![forbid(unsafe_code)]
#![doc = include_str!("../README.md")]
mod term;
use heather_k1::{Decl, Env, Expr, FieldDecl, Fuel, IndBlock, Kind, LevelExpr as L, Node, wire};
use k1_arena::{Arena, check};
use term::*;

/// Which field: the number of its constructor, and its own there.
pub type Place = (usize, usize);

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Kernel(heather_k1::Error),
    NotInductive(u32),
    Mutual,
    Indexed,
    Parameters,
    FunctionField(Place),
    DependentField(Place),
    UnsupportedField(Place),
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

/// How to compare the values of a field, at its type and with the instance for
/// it. The variables are the parameters of the target, each followed by the
/// instance for it.
#[derive(Clone)]
pub struct Compared {
    /// The universe of its type.
    pub level: L,
    /// [Class::test] of it.
    pub test: Expr,
    /// [Class::cases] of it.
    pub cases: Expr,
}
/// For each constructor, how to compare its fields. There is nothing to say about
/// the type itself or one of its parameters.
pub type Comparisons = Vec<Vec<Option<Compared>>>;

/// The class whose instance is made, and what goes with it. All of it is about
/// types in the lowest universe, and so is the instance. See [small].
#[derive(Clone, Copy)]
pub struct Class {
    pub class: u32,
    /// `(A: Sort 0) → class A → A → A → bool`.
    pub test: u32,
    /// `(A: Sort 0) → (d: class A) → Cases A (test A d)`.
    pub cases: u32,
    /// `(A: Sort 0) → (test: A → A → bool) → Cases A test → class A`.
    pub of: u32,
    /// The type of truth values, with `no` and `yes`.
    pub bool: u32,
    pub no: u32,
    pub yes: u32,
    /// Whether both are `yes`. It looks at the first one first.
    pub both: u32,
}
impl Class {
    fn bool(&self) -> T { call(self.bool, &[]) }
}
fn call(id: u32, args: &[T]) -> T { global(id, vec![]).apps(args) }

/// The same block in the lowest universe. Its constants still take levels.
pub fn small(block: &IndBlock) -> Result<IndBlock> {
    let zeros = vec![L::zero(); block.univ_params.into()];
    let mut fuel = Fuel::new(1_000_000);
    let mut b = block.clone();
    for e in &mut b.params { *e = fuel.levels(e, &zeros)?; }
    for member in &mut b.members {
        member.sort = member.sort.subst(&zeros)?;
        for f in member.ctors.iter_mut().flat_map(|c| &mut c.fields) {
            if let FieldDecl::Plain(e) = f { *e = fuel.levels(e, &zeros)?; }
        }
    }
    Ok(b)
}

/// The types of the fields that need a comparison, by constructor. Their
/// variables are the parameters of the type.
pub fn field_types(block: &IndBlock) -> Result<Vec<Vec<Option<Expr>>>> {
    let [member] = block.members.as_slice() else { return Err(Error::Mutual) };
    member.ctors.iter().enumerate().map(|(i, c)| {
        c.fields.iter().enumerate().map(|(j, f)| match f {
            FieldDecl::Rec { tele, .. } if !tele.is_empty() => Err(Error::FunctionField((i, j))),
            FieldDecl::Rec { .. } => Ok(None),
            FieldDecl::Plain(e) => match &**e {
                Node::Pi(..) => Err(Error::FunctionField((i, j))),
                Node::Var(k) if *k as usize >= j => Ok(None),
                _ => before_fields(e, j)?.ok_or(Error::DependentField((i, j))).map(Some),
            },
        }).collect()
    }).collect()
}

/// A type that stands after `j` fields, without them. There is none if it
/// mentions one.
fn before_fields(e: &Expr, j: usize) -> Result<Option<Expr>> {
    fn lower(e: &Expr, j: usize, cut: usize, found: &mut bool) -> heather_k1::Result<Expr> {
        if e.loose_bvars() <= cut as u64 { return Ok(e.clone()) }
        if let Node::Var(i) = &**e {
            *found |= (*i as usize) < cut + j;
            return Ok(Node::Var(i.saturating_sub(j as u32)).expr())
        }
        Ok(e.map(found, |found, x, by| lower(x, j, cut + by as usize, found), |_, l| Ok(l.clone()))?.expr())
    }
    let mut found = false;
    let lowered = lower(e, j, 0, &mut found)?;
    Ok((!found).then_some(lowered))
}

/// What to make.
#[derive(Clone, Copy)]
enum Goal<'a> {
    /// The reference prefix says which universe a field is in.
    Ext(Option<&'a Env>),
    Equality(&'a Comparisons, Class),
}

struct Field {
    ty: T,
    level: L,
    comparison: Comparison,
}
#[derive(Clone)]
enum Comparison {
    Recursive,
    /// Its test and its cases.
    Known(T, T),
    Unused,
}
struct Shape {
    eta: bool,
    ty: T,
    level: L,
    high: L,
    /// The recursor.
    rec: u32,
    levels: Vec<L>,
    actual: Vec<T>,
    fields: Vec<Vec<Field>>,
}
struct Target<'a> {
    shape: Shape,
    args: Tele,
    /// The variables of `args`.
    scope: Vec<T>,
    universes: u16,
    goal: Goal<'a>,
}
struct Family<'a> {
    eta: bool,
    id: u32,
    universes: u16,
    domains: &'a [Expr],
    level: &'a L,
}

impl<'a> Target<'a> {
    fn read(env: &Env, i: u32, goal: Goal<'a>) -> Result<Self> {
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
        Self::build(family, rows, goal)
    }

    fn build<'b>(
        family: Family<'_>, rows: impl ExactSizeIterator<Item = Result<&'b [FieldDecl]>>, goal: Goal<'a>,
    ) -> Result<Self> {
        let Family { eta, id: i, universes, domains, level } = family;
        let ext = matches!(goal, Goal::Ext(_));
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
        if count > 64 { return Err(Error::TooLarge) }
        // An instance is about the block that [small] gives.
        let levels: Vec<_> = (0..universes).map(|p| if ext { L::param(p) } else { L::zero() }).collect();
        let mut args = Tele::default();
        let (mut actual, mut parameters, mut scope) = (vec![], vec![], vec![]);
        for dom in domains {
            let Node::Sort(u) = &**dom else {
                return Err(Error::Parameters);
            };
            let a = args.push(&atom(dom.clone()));
            actual.push(a.clone());
            scope.push(a.clone());
            let comparison = match goal {
                Goal::Ext(_) => Comparison::Unused,
                Goal::Equality(_, c) => {
                    let given = args.push(&call(c.class, std::slice::from_ref(&a)));
                    scope.push(given.clone());
                    let at = [a.clone(), given];
                    Comparison::Known(call(c.test, &at), call(c.cases, &at))
                }
            };
            parameters.push((a, u.clone(), comparison));
        }
        let high = level.max(&L::constant(1));
        let ty = global(i, levels.clone()).apps(&actual);
        let mut fields = vec![];
        for (at, row) in rows.enumerate() {
            let fs = row?;
            if fs.len() > 16 {
                return Err(Error::TooLarge);
            }
            let mut row = vec![];
            for (j, f) in fs.iter().enumerate() {
                let place = (at, j);
                let field = match f {
                    FieldDecl::Rec { tele, .. } => {
                        if !tele.is_empty() {
                            return Err(Error::FunctionField(place));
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
                    FieldDecl::Plain(e) => match (&**e, goal) {
                        (Node::Pi(..), _) => return Err(Error::FunctionField(place)),
                        (Node::Var(k), _) if *k as usize >= j => {
                            let (a, u, comparison) = parameters
                                .iter()
                                .rev()
                                .nth(*k as usize - j)
                                .ok_or(Error::DependentField(place))?;
                            Field {
                                ty: a.clone(),
                                level: u.clone(),
                                comparison: comparison.clone(),
                            }
                        }
                        (_, Goal::Equality(known, _)) => {
                            let e = before_fields(e, j)?.ok_or(Error::DependentField(place))?;
                            let known = known.get(at).and_then(|row| row.get(j)?.as_ref())
                                .ok_or(Error::UnsupportedField(place))?;
                            Field {
                                ty: open(e, &actual),
                                level: known.level.clone(),
                                comparison: Comparison::Known(open(known.test.clone(), &scope), open(known.cases.clone(), &scope)),
                            }
                        }
                        _ if e.loose_bvars() != 0 => return Err(Error::DependentField(place)),
                        (Node::Nat, _) => Field { ty: atom(e.clone()), level: L::zero(), comparison: Comparison::Unused },
                        (_, Goal::Ext(env)) => {
                            let env = env.ok_or(Error::UnsupportedField(place))?;
                            let head = env.whnf(universes, e, 100_000)?;
                            if matches!(&*head, Node::Pi(..)) {
                                return Err(Error::FunctionField(place));
                            }
                            let sort = env.infer(universes, e, 100_000)?;
                            let sort = env.whnf(universes, &sort, 100_000)?;
                            let Node::Sort(u) = &*sort else {
                                return Err(Error::UnsupportedField(place));
                            };
                            Field {
                                ty: atom(e.clone()),
                                level: u.clone(),
                                comparison: Comparison::Unused,
                            }
                        }
                    },
                };
                row.push(field);
            }
            fields.push(row);
        }
        Ok(Self {
            shape: Shape { eta, ty, level: level.clone(), high, rec, levels, actual, fields },
            args,
            scope,
            universes: if ext { universes } else { 0 },
            goal,
        })
    }
    fn terms(&self) -> (T, T) {
        let s = &self.shape;
        let (ty, body) = match self.goal {
            Goal::Ext(_) => ext_terms(self),
            Goal::Equality(_, c) => {
                // The proof has some functions in many places. As closed terms
                // they are written once.
                let once = |f: T| once(self.args.lam(f)).apps(&self.scope);
                let test = s.test(&c);
                let tags = (0..s.fields.len()).map(|i| once(s.discriminator(i))).collect::<Vec<_>>();
                let right = s.judge(&c, &once(test.clone()), &tags);
                (call(c.class, std::slice::from_ref(&s.ty)), call(c.of, &[s.ty.clone(), test, right]))
            }
        };
        (self.args.pi(ty), self.args.lam(body))
    }

}

/// Return one opaque theorem with projections inlined into its type.
pub fn derive_ext(env: &Env, ind_id: u32) -> Result<Decl> {
    let t = Target::read(env, ind_id, Goal::Ext(Some(env)))?;
    let mut arena = Arena::new(true);
    let (ty, body) = t.terms();
    let decl = Decl::Def { univ_params: t.universes, ty: ty.emit(&mut arena)?, body: body.emit(&mut arena)?, reducible: false };
    env.check_decl(&decl, 100_000_000)?;
    Ok(decl)
}

/// A checked family in the destination arena.
#[derive(Clone, Copy)]
pub struct ArenaTarget<'a> {
    pub id: u32,
    pub block: &'a IndBlock,
}

/// Publish an instance of `class` for the family, as a transparent definition,
/// and return its slot and roots. The block has to be [small].
pub fn derive_decidable_eq_arena(db: &mut Arena, target: ArenaTarget<'_>, known: &Comparisons, class: Class, fuel: u64)
    -> Result<(u32, check::Decl)>
{
    publish(db, target, Goal::Equality(known, class), fuel)
}

/// Publish an opaque extensionality theorem and return its slot and roots.
/// `prefix` has the declarations before the family. Only a field whose type has
/// to be computed needs it.
pub fn derive_ext_arena(db: &mut Arena, target: ArenaTarget<'_>, prefix: Option<&Env>, fuel: u64)
    -> Result<(u32, check::Decl)>
{
    publish(db, target, Goal::Ext(prefix), fuel)
}

fn publish(db: &mut Arena, target: ArenaTarget<'_>, goal: Goal<'_>, fuel: u64)
    -> Result<(u32, check::Decl)>
{
    let ArenaTarget { id, block } = target;
    db.decl_type(id)?;
    let [member] = block.members.as_slice() else { return Err(Error::Mutual) };
    if !member.indices.is_empty() { return Err(Error::Indexed) }
    let rows = member.ctors.iter().map(|c| Ok(c.fields.as_slice()));
    let family = Family {
        eta: block.eta, id, universes: block.univ_params, domains: &block.params, level: &member.sort,
    };
    let t = Target::build(family, rows, goal)?;
    let (ty, body) = t.terms();
    let cp = db.checkpoint();
    let roots = ty.emit_id(db).and_then(|ty| Ok((ty, body.emit_id(db)?)));
    let (ty, body) = match roots {
        Ok(pair) => pair,
        Err(e) => {
            db.rewind(cp)?;
            return Err(e.into());
        }
    };
    let decl = if matches!(goal, Goal::Ext(_)) { check::Decl::Theorem(ty, body) } else { check::Decl::Def(ty, body) };
    let slot = db.add_checked(cp, t.universes, decl, fuel)?;
    Ok((slot, decl))
}

fn ext_terms(t: &Target<'_>) -> (T, T) {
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
/// What to do with a value of `r(bit)` where `bit` says whether `p` holds.
struct Arms {
    r: T,
    yes: T,
    no: T,
}
impl Arms {
    fn push(tele: &mut Tele, c: &Class, p: &T) -> Self {
        let r = tele.push(&pi(&c.bool(), |_| sort(&L::zero())));
        let yes = tele.push(&pi(p, |_| r.app(&call(c.yes, &[]))));
        let no = tele.push(&pi(&neg(p), |_| r.app(&call(c.no, &[]))));
        Self { r, yes, no }
    }
}
/// `Cases A test = (x y: A) → judged (x = y) (test x y)`, and this is `judged`.
fn judged(c: &Class, p: &T, bit: &T) -> T {
    let mut tele = Tele::default();
    let arms = Arms::push(&mut tele, c, p);
    tele.pi(arms.r.app(bit))
}

impl Shape {
    fn ctor(&self, i: usize, xs: &[T]) -> T {
        global(self.rec - self.fields.len() as u32 + i as u32, self.levels.clone()).apps(&self.actual).apps(xs)
    }
    // K1 minors take all fields, then the IHs for recursive fields in order. The
    // branch gets those by field.
    fn cases(
        &self,
        x: &T,
        u: &L,
        motive: impl Fn(&T) -> T,
        branch: impl Fn(usize, &T, &[T], &[Option<T>]) -> T,
    ) -> T {
        let m = lam(&self.ty, |z| motive(z));
        let minors = self
            .fields
            .iter()
            .enumerate()
            .map(|(i, fs)| {
                let mut tele = Tele::default();
                let xs = fs.iter().map(|f| tele.push(&f.ty)).collect::<Vec<_>>();
                let inner = fs.iter().zip(&xs).map(|(f, v)| {
                    matches!(f.comparison, Comparison::Recursive).then(|| tele.push(&motive(v)))
                }).collect::<Vec<_>>();
                tele.lam(branch(i, &self.ctor(i, &xs), &xs, &inner))
            })
            .collect::<Vec<_>>();
        if self.eta {
            let mut result = minors[0].clone();
            for j in 0..self.fields[0].len() {
                result = result.app(&global(self.rec + j as u32, self.levels.clone()).apps(&self.actual).app(x));
            }
            return result
        }
        let mut levels = self.levels.clone();
        levels.push(u.clone());
        global(self.rec, levels).apps(&self.actual).app(&m).apps(&minors).app(x)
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
    /// A type that has a value at the constructor `i` only.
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
    /// Whether two values are equal, as a program: the same constructor, and
    /// then field by field.
    fn test(&self, c: &Class) -> T {
        lam(&self.ty, |x| self.cases(x, &self.level, |_| pi(&self.ty, |_| c.bool()), |i, _, xs, inner| {
            lam(&self.ty, |y| self.cases(y, &L::zero(), |_| c.bool(), |k, _, ys, _| {
                if i != k { return call(c.no, &[]) }
                let tests = self.fields[i].iter().enumerate().map(|(j, f)| match (&f.comparison, &inner[j]) {
                    (Comparison::Known(test, _), _) => test.app(&xs[j]).app(&ys[j]),
                    (_, same) => same.as_ref().unwrap().app(&ys[j]),
                }).collect::<Vec<_>>();
                all(c, &tests)
            }))
        }))
    }

    /// That the test is right, as a way to go on after it. `test` is the
    /// function of [Self::test], and `tags` are the [Self::discriminator]s.
    fn judge(&self, c: &Class, test: &T, tags: &[T]) -> T {
        let goal = |a: &T, b: &T| judged(c, &id(&self.ty, a, b), &test.app(a).app(b));
        lam(&self.ty, |x| self.cases(x, &self.high, |a| pi(&self.ty, |b| goal(a, b)), |i, a, xs, inner| {
            lam(&self.ty, |y| self.cases(y, &self.high, |b| goal(a, b), |k, b, ys, _| {
                let p = id(&self.ty, a, b);
                let mut tele = Tele::default();
                let arms = Arms::push(&mut tele, c, &p);
                if i == k { return tele.lam(self.same_constructor(c, test, (i, xs, ys), inner, &arms)) }
                // Transport unit into the empty fiber of a different constructor.
                let refute = lam(&p, |path| transport(&self.ty, a, path, &atom(Node::Triv(L::zero()).expr()), |z| tags[i].app(z)));
                tele.lam(arms.no.app(&refute))
            }))
        }))
    }

    // A failed field refutes whole-value equality by projecting a hypothetical path.
    fn same_constructor(&self, c: &Class, test: &T, (i, xs, ys): (usize, &[T], &[T]), inner: &[Option<T>], arms: &Arms) -> T {
        let a = self.ctor(i, xs);
        let p = id(&self.ty, &a, &self.ctor(i, ys));
        let fields = &self.fields[i];
        let tests = fields.iter().enumerate().map(|(j, f)| {
            let test = if let Comparison::Known(test, _) = &f.comparison { test } else { test };
            test.app(&xs[j]).app(&ys[j])
        }).collect::<Vec<_>>();
        let mut steps = vec![];
        let mut paths = vec![];
        for (j, f) in fields.iter().enumerate() {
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
            let cases = match &f.comparison {
                Comparison::Known(_, cases) => cases.app(&xs[j]),
                _ => inner[j].clone().unwrap(),
            };
            // What is still to be tested stays in the type.
            let after = &tests[j + 1..];
            let r = lam(&c.bool(), |bit| arms.r.app(&if after.is_empty() { bit.clone() } else { call(c.both, &[bit.clone(), all(c, after)]) }));
            steps.push((cases.app(&ys[j]).app(&r), ok, reject));
        }
        let success = arms.yes.app(&self.congruence(i, xs, ys, &paths));
        steps
            .into_iter()
            .rev()
            .fold(success, |rest, (cases, ok, reject)| {
                cases.app(&ok.lam(rest)).app(&reject)
            })
    }
}

/// Whether all of these are `yes`.
fn all(c: &Class, tests: &[T]) -> T {
    let Some((last, before)) = tests.split_last() else { return call(c.yes, &[]) };
    before.iter().rev().fold(last.clone(), |rest, test| call(c.both, &[test.clone(), rest]))
}
