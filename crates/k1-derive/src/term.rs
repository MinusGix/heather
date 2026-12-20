//! Fresh locals survive insertion under arbitrary binders. Resolve them to
//! de Bruijn indices only while emitting the arena DAG.
use heather_k1::{Error, Expr, LevelExpr, Result};
use k1_arena::{Arena, ExprId, Tag};
use std::rc::Rc;

#[derive(Clone)]
pub struct T(Rc<Term>);
enum Term {
    Local,
    Closed(Expr),
    Bind(Tag, T, T, T),
    Make(Tag, Vec<T>),
}
pub fn atom(e: Expr) -> T {
    T(Rc::new(Term::Closed(e)))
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
        let id = self.lower(a, &mut vec![], &mut 500_000)?;
        a.export(id)
    }
    fn lower(&self, a: &mut Arena, ctx: &mut Vec<T>, budget: &mut usize) -> Result<ExprId> {
        *budget = budget.checked_sub(1).ok_or(Error::Fuel)?;
        match &*self.0 {
            Term::Local => a.var(
                ctx.iter()
                    .rev()
                    .position(|x| Rc::ptr_eq(&x.0, &self.0))
                    .ok_or(Error::InvalidBlock)? as u32,
            ),
            Term::Closed(e) => a.import(e),
            Term::Bind(tag, x, ty, b) => {
                let dom = ty.lower(a, ctx, budget)?;
                ctx.push(x.clone());
                let body = b.lower(a, ctx, budget)?;
                ctx.pop();
                a.make(*tag, &[dom, body])
            }
            Term::Make(tag, args) => {
                let ids = args
                    .iter()
                    .map(|t| t.lower(a, ctx, budget))
                    .collect::<Result<Vec<_>>>()?;
                a.make(*tag, &ids)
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
