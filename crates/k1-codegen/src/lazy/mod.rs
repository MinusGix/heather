//! Opt-in call-by-need backend for long inductive inputs.
use crate::{AbiType, C99Module, Error, Ir, Program, Result, erase, infer_c_abi};
use heather_k1::{Env, Expr};
use std::fmt::Write;

/// Compile a closed List<Nat> -> Nat function to freestanding C99.
/// The byte slice is copied iteratively into a caller-owned two-space heap.
/// Unlike the strict ABI, only demanded computations can report faults.
/// Supports first-order recursive fields, lambdas and Nat recursion.
pub fn emit_lazy_bytes(env: &Env, root: &Expr) -> Result<C99Module> {
    let (params, result) = infer_c_abi(env, root)?;
    if params != [AbiType::U64Slice] || result != AbiType::U64 {
        return Err(Error::Unsupported("expected List<Nat> -> Nat"));
    }
    let program = erase(env, root)?;
    let mut emitter = Graph {
        program: &program,
        bodies: Vec::new(),
        globals: Default::default(),
        minors: vec![0],
    };
    let entry = emitter.expr(program.ir())?;
    let header = include_str!("lazy.h").to_owned();
    let mut implementation = header.clone();
    implementation.push_str(include_str!("heap.c"));
    for (i, body) in emitter.bodies.iter().enumerate() {
        writeln!(implementation, "static Ref b{i}(Heap *h, Ref e) {{
    (void)h; (void)e;
    return {body};
}}").unwrap();
    }
    writeln!(implementation, "static Ref entry(Heap *h, Ref e) {{
    (void)h; (void)e;
    return {entry};
}}").unwrap();
    implementation.push_str("static Body const bodies[] = {");
    for i in 0..emitter.bodies.len() {
        write!(implementation, "b{i},").unwrap();
    }
    implementation.push_str("entry};\nstatic const unsigned minors[] = {");
    for i in emitter.minors {
        write!(implementation, "{i},").unwrap();
    }
    implementation.push_str("};\n");
    implementation.push_str(include_str!("reduce.c"));
    Ok(C99Module { implementation, header })
}

struct Graph<'a> {
    program: &'a Program,
    bodies: Vec<String>,
    globals: std::collections::HashMap<u32, (usize, usize)>,
    minors: Vec<usize>,
}

impl Graph<'_> {
    fn body(&mut self, e: &Ir) -> Result<usize> {
        let code = self.expr(e)?;
        self.bodies.push(code);
        Ok(self.bodies.len() - 1)
    }

    // A partial application only pushes a binding. Enter compiled code
    // once all consecutive lambda arguments are available.
    fn closure(&mut self, mut e: &Ir) -> Result<(usize, usize)> {
        let mut arity = 1;
        while let Ir::Lam(body) = e {
            arity += 1;
            e = body;
        }
        Ok((self.body(e)?, arity))
    }

    fn expr(&mut self, e: &Ir) -> Result<String> {
        use Ir::*;
        Ok(match e {
            Local(i) => format!("local(h,e,{i})"),
            Nat(n) => format!("num(h,UINT64_C({n}))"),
            Trap | Unit => "put(h,FAIL,0,0,0)".into(),
            Succ(x) => format!("put(h,INC,0,{},0)", self.expr(x)?),
            Lam(body) => {
                let (i, n) = self.closure(body)?;
                format!("put(h,FUN,{i},e,{n})")
            }
            Global(id) => {
                let (i, n) = if let Some(v) = self.globals.get(id) {
                    *v
                } else {
                    let v = self.closure(&self.program.globals[id])?;
                    self.globals.insert(*id, v);
                    v
                };
                format!("put(h,FUN,{i},0,{n})")
            }
            Let(x, body) => {
                let (i, n) = self.closure(body)?;
                format!("app(h,put(h,FUN,{i},e,{n}),{})", self.expr(x)?)
            }
            Call(f, x) => format!("app(h,{},{})", self.expr(f)?, self.expr(x)?),
            Pack { tag, fields, recursive } => {
                let mut tail = "0".to_owned();
                for (i, field) in fields.iter().enumerate().rev() {
                    let rec = usize::from(recursive.contains(&i));
                    tail = format!("put(h,LINK,{rec},{},{tail})", self.expr(field)?);
                }
                format!("put(h,CON,{tag},{tail},0)")
            }
            Fold { first, arms, target, has_telescope: false } => {
                let codes = arms.iter().map(|arm| self.body(arm)).collect::<Result<Vec<_>>>()?;
                let offset = self.minors.len();
                self.minors.extend([*first, arms.len()]);
                self.minors.extend(codes);
                format!("put(h,FOLD,{offset},{},e)", self.expr(target)?)
            }
            Iter { base, step, count } => {
                let n = self.expr(count)?;
                if crate::predecessor(base, step) {
                    return Ok(format!("put(h,DEC,0,{n},0)"));
                }
                let b = self.expr(base)?;
                if let Lam(f) = &**step && let Lam(g) = &**f {
                    match &**g {
                        Succ(x) if **x == Local(0) => return Ok(format!("put(h,ADD,0,{b},{n})")),
                        Call(f, x) if **x == Local(0) && self.is_pred(f) =>
                            return Ok(format!("put(h,SUB,0,{b},{n})")),
                        _ => {}
                    }
                }
                format!("put(h,ITER,0,{n},put(h,LINK,0,{b},{}))", self.expr(step)?)
            }
            _ => return Err(Error::Unsupported("lazy C expression")),
        })
    }

    fn is_pred(&self, e: &Ir) -> bool {
        let Ir::Global(id) = e else { return false };
        matches!(&*self.program.globals[id], Ir::Iter { base, step, count }
            if **count == Ir::Local(0) && crate::predecessor(base, step))
    }
}
