//! Fresh locals survive insertion under arbitrary binders. Resolve them to
//! de Bruijn indices only while emitting the arena DAG.
use heather_k1::hash::HashMap;
use heather_k1::{Error, Expr, LevelExpr, Result};
use k1_arena::{Arena, ExprId, Tag};
use std::rc::Rc;

// The elaborator can disable global interning. Share within each emitted
// root regardless, using resolved indices (a local can occur at many depths).
#[derive(Default)]
struct Sharing {
    vars: Vec<ExprId>,
    atoms: HashMap<Expr, ExprId>,
    nodes: HashMap<(Tag, [ExprId; 4]), ExprId>,
    opened: HashMap<(Expr, Vec<ExprId>), ExprId>,
    once: HashMap<*const Term, ExprId>,
}
impl Sharing {
    fn make(&mut self, a: &mut Arena, tag: Tag, kids: &[ExprId]) -> Result<ExprId> {
        // All compound tags have a fixed, nonzero arity of at most four.
        let mut key = [kids[0]; 4];
        key[..kids.len()].copy_from_slice(kids);
        let slot = self.nodes.entry((tag, key));
        Ok(match slot {
            std::collections::hash_map::Entry::Occupied(e) => *e.get(),
            std::collections::hash_map::Entry::Vacant(e) => *e.insert(a.make(tag, kids)?),
        })
    }
}

#[derive(Clone)]
pub struct T(Rc<Term>);
enum Term {
    Local,
    Closed(Expr),
    /// A term with variables, and what stands for them, the last one for `Var(0)`.
    Open(Expr, Vec<T>),
    Bind(Tag, T, T, T),
    Make(Tag, Vec<T>),
    /// A closed term that is used in many places.
    Once(T),
}
pub fn atom(e: Expr) -> T {
    T(Rc::new(Term::Closed(e)))
}
pub fn open(e: Expr, args: &[T]) -> T {
    if e.loose_bvars() == 0 { return atom(e) }
    T(Rc::new(Term::Open(e, args.to_vec())))
}
pub fn once(x: T) -> T {
    T(Rc::new(Term::Once(x)))
}
pub fn global(id: u32, levels: Vec<LevelExpr>) -> T {
    atom(heather_k1::Node::Const(id, levels).expr())
}
pub fn node(tag: Tag, args: &[&T]) -> T {
    T(Rc::new(Term::Make(
        tag,
        args.iter().map(|t| (*t).clone()).collect(),
    )))
}
impl T {
    pub fn app(&self, arg: &Self) -> Self {
        node(Tag::App, &[self, arg])
    }
    pub fn apps(&self, args: &[T]) -> Self {
        args.iter().fold(self.clone(), |f, x| f.app(x))
    }
    pub fn emit(&self, a: &mut Arena) -> Result<Expr> {
        let id = self.emit_id(a)?;
        a.export(id)
    }
    pub fn emit_id(&self, a: &mut Arena) -> Result<ExprId> {
        self.lower(a, &mut vec![], &mut 2_000_000, &mut Sharing::default())
    }
    fn lower(&self, a: &mut Arena, ctx: &mut Vec<T>, budget: &mut usize,
        sharing: &mut Sharing) -> Result<ExprId> {
        *budget = budget.checked_sub(1).ok_or(Error::Fuel)?;
        match &*self.0 {
            Term::Local => {
                let i = ctx.iter().rev().position(|x| Rc::ptr_eq(&x.0, &self.0))
                    .ok_or(Error::InvalidBlock)?;
                while sharing.vars.len() <= i {
                    sharing.vars.push(a.var(sharing.vars.len() as u32)?);
                }
                Ok(sharing.vars[i])
            }
            Term::Closed(e) => {
                if let Some(&id) = sharing.atoms.get(e) { return Ok(id) }
                let id = a.import(e)?;
                sharing.atoms.insert(e.clone(), id);
                Ok(id)
            }
            Term::Open(e, args) => {
                let args = args.iter().map(|x| x.lower(a, ctx, budget, sharing)).collect::<Result<Vec<_>>>()?;
                let key = (e.clone(), args);
                if let Some(&id) = sharing.opened.get(&key) { return Ok(id) }
                let mut id = a.import(e)?;
                for (i, &x) in key.1.iter().enumerate().rev() {
                    let x = a.shift(x, i as u32, 0)?;
                    id = a.subst(id, x)?;
                }
                sharing.opened.insert(key, id);
                Ok(id)
            }
            Term::Once(x) => {
                if let Some(&id) = sharing.once.get(&Rc::as_ptr(&self.0)) { return Ok(id) }
                let id = x.lower(a, &mut vec![], budget, sharing)?;
                sharing.once.insert(Rc::as_ptr(&self.0), id);
                Ok(id)
            }
            Term::Bind(tag, x, ty, b) => {
                let dom = ty.lower(a, ctx, budget, sharing)?;
                ctx.push(x.clone());
                let body = b.lower(a, ctx, budget, sharing)?;
                ctx.pop();
                sharing.make(a, *tag, &[dom, body])
            }
            Term::Make(tag, args) => {
                let first = args[0].lower(a, ctx, budget, sharing)?;
                let mut ids = [first; 4];
                for (i, arg) in args.iter().enumerate().skip(1) {
                    ids[i] = arg.lower(a, ctx, budget, sharing)?;
                }
                sharing.make(a, *tag, &ids[..args.len()])
            }
        }
    }
}
#[derive(Default)]
pub struct Tele(Vec<(T, T)>);
impl Tele {
    pub fn push(&mut self, ty: &T) -> T {
        let x = T(Rc::new(Term::Local));
        self.0.push((x.clone(), ty.clone()));
        x
    }
    fn bind(&self, tag: Tag, body: T) -> T {
        self.0.iter().rev().fold(body, |b, (x, ty)| {
            T(Rc::new(Term::Bind(tag, x.clone(), ty.clone(), b)))
        })
    }
    pub fn lam(&self, body: T) -> T {
        self.bind(Tag::Lam, body)
    }
    pub fn pi(&self, body: T) -> T {
        self.bind(Tag::Pi, body)
    }
}
pub fn lam(ty: &T, f: impl FnOnce(&T) -> T) -> T {
    let mut tele = Tele::default();
    let x = tele.push(ty);
    tele.lam(f(&x))
}
pub fn pi(ty: &T, f: impl FnOnce(&T) -> T) -> T {
    let mut tele = Tele::default();
    let x = tele.push(ty);
    tele.pi(f(&x))
}
pub fn id(ty: &T, x: &T, y: &T) -> T {
    node(Tag::Id, &[ty, x, y])
}
pub fn refl(ty: &T, x: &T) -> T {
    node(Tag::Refl, &[ty, x])
}
pub fn transport(ty: &T, x: &T, path: &T, base: &T, f: impl FnOnce(&T) -> T) -> T {
    let motive = lam(ty, |y| lam(&id(ty, x, y), |_| f(y)));
    node(Tag::J, &[&motive, base, path])
}
