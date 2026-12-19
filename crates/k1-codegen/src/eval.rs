use super::{Error, Ir, Program, Result};
use std::rc::Rc;

#[derive(Debug, Clone)]
pub enum Value<'a> {
    Unit,
    Nat(u64),
    Pair(Rc<[Self]>),
    Corec(Rc<[Self]>),
    Data(usize, Rc<[Self]>, &'a [usize]),
    Closure(&'a Ir, Rc<[Self]>),
}

impl Program {
    pub fn run(&self, fuel: u64) -> Result<Value<'_>> {
        Machine(fuel).eval(self.ir(), &[])
    }
}

struct Machine(u64);
impl Machine {
    fn tick(&mut self) -> Result<()> {
        self.0 = self.0.checked_sub(1).ok_or(heather_k1::Error::Fuel)?;
        Ok(())
    }

    fn call<'a>(&mut self, f: Value<'a>, x: Value<'a>) -> Result<Value<'a>> {
        let Value::Closure(body, env) = f else {
            return Err(Error::InvalidIr);
        };
        let mut locals = env.to_vec();
        locals.push(x);
        self.eval(body, &locals)
    }

    fn fold<'a>(&mut self, v: &Value<'a>, first: usize, arms: &[Value<'a>]) -> Result<Value<'a>> {
        self.tick()?;
        let Value::Data(tag, xs, rec) = v else {
            return Err(Error::InvalidIr);
        };
        let mut f = arms.get(tag - first).ok_or(Error::InvalidIr)?.clone();
        for x in xs.iter() {
            f = self.call(f, x.clone())?
        }
        for &i in *rec {
            let ih = self.fold(&xs[i], first, arms)?;
            f = self.call(f, ih)?;
        }
        Ok(f)
    }

    fn eval<'a>(&mut self, e: &'a Ir, env: &[Value<'a>]) -> Result<Value<'a>> {
        self.tick()?;
        use Ir::*;
        Ok(match e {
            Unit => Value::Unit,
            Nat(n) => Value::Nat(*n),
            Local(i) => env[env.len() - 1 - i].clone(),
            Succ(x) => {
                let Value::Nat(n) = self.eval(x, env)? else {
                    return Err(Error::InvalidIr);
                };
                Value::Nat(n.checked_add(1).ok_or(Error::Overflow)?)
            }
            Lam(b) => Value::Closure(b, env.into()),
            Let(x, b) => {
                let mut locals = env.to_vec();
                locals.push(self.eval(x, env)?);
                self.eval(b, &locals)?
            }
            Call(f, x) => {
                let f = self.eval(f, env)?;
                let x = self.eval(x, env)?;
                self.call(f, x)?
            }
            Pair(xs) => Value::Pair(self.many(xs, env)?),
            Corec(xs) => Value::Corec(self.many(xs, env)?),
            Proj(p, i) => {
                let Value::Corec(xs) = self.eval(p, env)? else {
                    return Err(Error::InvalidIr);
                };
                let [Value::Pair(table), inputs @ ..] = &*xs else {
                    return Err(Error::InvalidIr);
                };
                let mut step = self.call(table[*i].clone(), Value::Unit)?;
                for input in inputs {
                    step = self.call(step, input.clone())?;
                }
                step
            }
            Field(p, i) => {
                let (Value::Pair(xs) | Value::Corec(xs)) = self.eval(p, env)? else {
                    return Err(Error::InvalidIr);
                };
                xs[*i].clone()
            }
            Pack {
                tag,
                fields,
                recursive,
            } => Value::Data(*tag, self.many(fields, env)?, recursive),
            Fold {
                first,
                arms,
                target,
            } => {
                let arms = self.many(arms, env)?;
                let target = self.eval(target, env)?;
                self.fold(&target, *first, &arms)?
            }
            Iter { base, step, count } => {
                let mut acc = self.eval(base, env)?;
                let step = self.eval(step, env)?;
                let Value::Nat(n) = self.eval(count, env)? else {
                    return Err(Error::InvalidIr);
                };
                for i in 0..n {
                    let f = self.call(step.clone(), Value::Nat(i))?;
                    acc = self.call(f, acc)?;
                }
                acc
            }
        })
    }
    fn many<'a>(&mut self, xs: &'a [Ir], env: &[Value<'a>]) -> Result<Rc<[Value<'a>]>> {
        xs.iter().map(|e| self.eval(e, env)).collect()
    }
}
