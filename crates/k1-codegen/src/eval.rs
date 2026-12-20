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
        Machine { fuel, depth: 0, program: self }.eval(self.ir(), &[])
    }
}

struct Machine<'a> {
    program: &'a Program,
    fuel: u64,
    depth: usize,
}
impl<'a> Machine<'a> {
    fn tick(&mut self) -> Result<()> {
        self.fuel = self.fuel.checked_sub(1).ok_or(heather_k1::Error::Fuel)?;
        Ok(())
    }

    fn frame<T>(&mut self, run: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.depth >= super::FRAME_LIMIT {
            return Err(Error::DepthLimit);
        }
        self.tick()?;
        self.depth += 1;
        let result = run(self);
        self.depth -= 1;
        result
    }

    fn call(&mut self, f: Value<'a>, x: Value<'a>) -> Result<Value<'a>> {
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

    fn force(&mut self, f: &Value<'a>) -> Result<Value<'a>> {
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

    fn fold(
        &mut self,
        v: &Value<'a>,
        first: usize,
        arms: &'a [Ir],
        env: &[Value<'a>],
    ) -> Result<Value<'a>> {
        self.frame(|m| m.fold_inner(v, first, arms, env))
    }

    fn fold_inner(
        &mut self,
        v: &Value<'a>,
        first: usize,
        arms: &'a [Ir],
        env: &[Value<'a>],
    ) -> Result<Value<'a>> {
        // A final recursive field needs only its waiting arm. Keep it on
        // the heap and still charge one fold per child, including leaves.
        let mut pending = Vec::new();
        let mut v = v;
        let mut f = 'descend: loop {
            // A recursive telescope yields a curried IH. Resume after each
            // live argument until the child actually produces a constructor.
            if matches!(v, Value::Closure(..) | Value::Thunk(..) | Value::Deferred(..)) {
                let mut captured = env.to_vec();
                captured.push(v.clone());
                break Value::Deferred(first, arms, captured.into());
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
                if i + 1 == xs.len() {
                    pending.push(f);
                    self.tick()?;
                    v = &xs[i];
                    continue 'descend;
                }
                let ih = self.fold(&xs[i], first, arms, env)?;
                f = self.call(f, ih)?;
            }
            break f;
        };
        while let Some(arm) = pending.pop() {
            f = self.call(arm, f)?;
        }
        Ok(f)
    }

    fn eval(&mut self, e: &'a Ir, env: &[Value<'a>]) -> Result<Value<'a>> {
        self.frame(|m| m.eval_inner(e, env))
    }

    fn eval_inner(&mut self, e: &'a Ir, env: &[Value<'a>]) -> Result<Value<'a>> {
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
            Recur(id,x) => {
                let code = self.program.globals.get(id).ok_or(Error::InvalidIr)?;
                let values = self.many(x, env)?;
                let mut body = &**code;
                for _ in 1..values.len() {
                    let Lam(inner) = body else { return Err(Error::InvalidIr) };
                    body = inner;
                }
                self.eval(body, &values)?
            }
            NatCase { test,zero,succ } => {
                let Value::Nat(n) = self.eval(test,env)? else { return Err(Error::InvalidIr) };
                if n == 0 { self.eval(zero,env)? } else {
                    let mut locals = env.to_vec();
                    locals.push(Value::Nat(n-1));
                    self.eval(succ,&locals)?
                }
            }
            Global(id) => {
                let code = self.program.globals.get(id).ok_or(Error::InvalidIr)?;
                Value::Closure(code, Rc::from([]))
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
                let (Value::Pair(xs) | Value::Corec(xs) | Value::Data(_, xs, _)) = &self.eval(p, env)? else {
                    return Err(Error::InvalidIr);
                };
                xs.get(*i).ok_or(Error::InvalidIr)?.clone()
            }
            Pack { .. } => self.pack(e, env)?,
            Fold {
                first,
                arms,
                target,
                ..
            } => {
                let target = self.eval(target, env)?;
                self.fold(&target, *first, arms, env)?
            }
            Iter { base, step, count } if super::predecessor(base, step) => {
                let Value::Nat(n) = self.eval(count, env)? else {
                    return Err(Error::InvalidIr);
                };
                Value::Nat(n.saturating_sub(1))
            }
            Iter { base, step, count } => {
                let mut acc = self.eval(base, env)?;
                let constant = super::constant_step(step);
                let step = self.eval(step, env)?;
                let Value::Nat(n) = self.eval(count, env)? else {
                    return Err(Error::InvalidIr);
                };
                let n = if constant { n.min(1) } else { n };
                for i in 0..n {
                    let f = self.call(step.clone(), Value::Nat(i))?;
                    acc = self.call(f, acc)?;
                }
                acc
            }
        })
    }
    // Evaluate a constructor spine left to right without spending a native
    // stack frame per list cell. Charge the same fuel as recursive eval.
    fn pack(&mut self, mut e: &'a Ir, env: &[Value<'a>]) -> Result<Value<'a>> {
        let mut pending = Vec::new();
        let mut value = loop {
            let Ir::Pack { tag, fields, recursive } = e else { return Err(Error::InvalidIr) };
            if let Some((tail @ Ir::Pack { .. }, prefix)) = fields.split_last() {
                let mut xs = Vec::with_capacity(fields.len());
                for x in prefix {
                    xs.push(self.eval(x, env)?);
                }
                pending.push((*tag, xs, recursive.as_slice()));
                self.tick()?;
                e = tail;
            } else {
                break Value::Data(*tag, self.many(fields, env)?, recursive);
            }
        };
        while let Some((tag, mut xs, rec)) = pending.pop() {
            xs.push(value);
            value = Value::Data(tag, xs.into(), rec);
        }
        Ok(value)
    }

    fn many(&mut self, xs: &'a [Ir], env: &[Value<'a>]) -> Result<Rc<[Value<'a>]>> {
        xs.iter().map(|e| self.eval(e, env)).collect()
    }
}

#[test]
fn force_impossible_body() {
    let suspended = Ir::Thunk(Box::new(Ir::Trap));
    let forced = Program {
        root: Box::new(Ir::Force(Box::new(suspended))),
        globals: Default::default(),
    };
    assert_eq!(forced.run(100).unwrap_err(), Error::Trap);
}
