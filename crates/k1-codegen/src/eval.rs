use super::{Error, Ir, Program, Result};
use std::rc::Rc;

#[derive(Debug, Clone)]
pub enum Value<'a> {
    Unit,
    Nat(u64),
    Pair(Rc<[Self]>),
    Corec(Rc<[Self]>),
    Data(usize, Rc<[Self]>, &'a [usize]),
    Thunk(&'a Ir, Rc<[Self]>),
    Closure(&'a Ir, Rc<[Self]>),
    /// Fold environment followed by the function producing a recursive child.
    Deferred(usize, &'a [Ir], Rc<[Self]>),
}

// Iteration can build a long chain even at constant evaluation depth.
// Detach uniquely owned children before Rc drops the slice recursively.
impl Drop for Value<'_> {
    fn drop(&mut self) {
        fn detach<'a>(v: &mut Value<'a>, pending: &mut Vec<Value<'a>>) {
            let xs = match v {
                Value::Pair(xs)
                | Value::Corec(xs)
                | Value::Data(_, xs, _)
                | Value::Thunk(_, xs)
                | Value::Closure(_, xs)
                | Value::Deferred(_, _, xs) => xs,
                _ => return,
            };
            if let Some(children) = Rc::get_mut(xs) {
                for child in children {
                    if !matches!(child, Value::Unit | Value::Nat(_)) {
                        pending.push(std::mem::replace(child, Value::Unit));
                    }
                }
            }
        }
        let mut pending = Vec::new();
        detach(self, &mut pending);
        while let Some(mut v) = pending.pop() {
            detach(&mut v, &mut pending);
        }
    }
}

impl Program {
    pub fn run(&self, fuel: u64) -> Result<Value<'_>> {
        Machine { fuel, depth: 0 }.eval(self.ir(), &[])
    }
}

struct Machine {
    fuel: u64,
    depth: usize,
}
impl Machine {
    fn frame<T>(&mut self, run: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.depth >= super::FRAME_LIMIT {
            return Err(Error::DepthLimit);
        }
        self.fuel = self.fuel.checked_sub(1).ok_or(heather_k1::Error::Fuel)?;
        self.depth += 1;
        let result = run(self);
        self.depth -= 1;
        result
    }

    fn call<'a>(&mut self, f: Value<'a>, x: Value<'a>) -> Result<Value<'a>> {
        if let Value::Deferred(first, arms, captured) = &f {
            let (child, env) = captured.split_last().ok_or(Error::InvalidIr)?;
            return self.frame(|m| {
                let next = m.call(child.clone(), x)?;
                m.fold(&next, *first, arms, env)
            });
        }
        let Value::Closure(body, env) = &f else {
            return Err(Error::InvalidIr);
        };
        let mut locals = env.to_vec();
        locals.push(x);
        self.eval(body, &locals)
    }

    fn force<'a>(&mut self, f: &Value<'a>) -> Result<Value<'a>> {
        match f {
            Value::Thunk(body, captured) => self.eval(body, captured),
            Value::Deferred(first, arms, captured) => self.frame(|m| {
                let (child, env) = captured.split_last().ok_or(Error::InvalidIr)?;
                let next = m.force(child)?;
                m.fold(&next, *first, arms, env)
            }),
            _ => Err(Error::InvalidIr),
        }
    }

    fn fold<'a>(
        &mut self,
        v: &Value<'a>,
        first: usize,
        arms: &'a [Ir],
        env: &[Value<'a>],
    ) -> Result<Value<'a>> {
        self.frame(|m| m.fold_inner(v, first, arms, env))
    }

    fn fold_inner<'a>(
        &mut self,
        v: &Value<'a>,
        first: usize,
        arms: &'a [Ir],
        env: &[Value<'a>],
    ) -> Result<Value<'a>> {
        // A recursive telescope yields a curried IH. Resume after each
        // live argument until the child actually produces a constructor.
        if matches!(v, Value::Closure(..) | Value::Thunk(..) | Value::Deferred(..)) {
            let mut captured = env.to_vec();
            captured.push(v.clone());
            return Ok(Value::Deferred(first, arms, captured.into()));
        }
        let Value::Data(tag, xs, rec) = v else {
            return Err(Error::InvalidIr);
        };
        let arm = arms.get(tag - first).ok_or(Error::InvalidIr)?;
        let mut f = self.eval(arm, env)?;
        for x in xs.iter() {
            f = self.call(f, x.clone())?
        }
        for &i in *rec {
            let ih = self.fold(&xs[i], first, arms, env)?;
            f = self.call(f, ih)?;
        }
        Ok(f)
    }

    fn eval<'a>(&mut self, e: &'a Ir, env: &[Value<'a>]) -> Result<Value<'a>> {
        self.frame(|m| m.eval_inner(e, env))
    }

    fn eval_inner<'a>(&mut self, e: &'a Ir, env: &[Value<'a>]) -> Result<Value<'a>> {
        use Ir::*;
        Ok(match e {
            Trap => return Err(Error::Trap),
            Unit => Value::Unit,
            Nat(n) => Value::Nat(*n),
            Local(i) => env[env.len() - 1 - i].clone(),
            Succ(x) => {
                let Value::Nat(n) = self.eval(x, env)? else {
                    return Err(Error::InvalidIr);
                };
                Value::Nat(n.checked_add(1).ok_or(Error::Overflow)?)
            }
            Thunk(b) => Value::Thunk(b, env.into()),
            Force(f) => {
                let thunk = self.eval(f, env)?;
                self.force(&thunk)?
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
                let Value::Corec(xs) = &self.eval(p, env)? else {
                    return Err(Error::InvalidIr);
                };
                let [Value::Pair(table), inputs @ ..] = &**xs else {
                    return Err(Error::InvalidIr);
                };
                let mut step = self.force(table.get(*i).ok_or(Error::InvalidIr)?)?;
                for input in inputs {
                    step = self.call(step, input.clone())?;
                }
                step
            }
            Field(p, i) => {
                let (Value::Pair(xs) | Value::Corec(xs)) = &self.eval(p, env)? else {
                    return Err(Error::InvalidIr);
                };
                xs.get(*i).ok_or(Error::InvalidIr)?.clone()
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
                ..
            } => {
                let target = self.eval(target, env)?;
                self.fold(&target, *first, arms, env)?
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

#[test]
fn force_impossible_body() {
    let suspended = Ir::Thunk(Box::new(Ir::Trap));
    let forced = Program(Box::new(Ir::Force(Box::new(suspended))));
    assert_eq!(forced.run(100).unwrap_err(), Error::Trap);
}
