mod fast;
pub(crate) mod exports;
use super::{Ir, Program};
use std::fmt::Write;

const RUNTIME: &str = concat!(include_str!("runtime.h"), include_str!("runtime.c"));

impl Program {
    /// Freestanding C99 translation unit. Call k1_run with a fresh Arena.
    /// Every call and pending fold arm reserves one slot. Each record
    /// reserves its field count.
    pub fn c99(&self) -> String {
        let mut gen_c = Emitter {
            out: RUNTIME.into(),
            next: 0,
            globals: Default::default(),
        };
        gen_c.program(None, self);
        gen_c.out
    }
}

struct Emitter {
    out: String,
    next: usize,
    globals: std::collections::HashSet<u32>,
}

// The first application uses the ordinary global symbol. Subsequent
// curried stages are private, including the saturated recursion target.
fn stage(id: u32, applied: usize) -> String {
    if applied == 1 { format!("fn_global_{id}") } else { format!("fn_global_{id}_{applied}") }
}

impl Emitter {
    fn program(&mut self, name: Option<&str>, program: &Program) {
        // Checked definitions refer only to earlier declarations. Emit in
        // ID order and share file-local functions across module exports.
        for (id, body) in &program.globals {
            if self.globals.insert(*id) {
                let mut inner = &**body;
                let mut arity = 1;
                while let Ir::Lam(next) = inner {
                    inner = next;
                    arity += 1;
                }
                // Only the checked first-order lowering emits NatCase.
                let mut case = inner;
                while let Ir::Succ(next) = case { case = next; }
                if matches!(case, Ir::NatCase { .. }) {
                    self.nat_loop(*id, arity, inner);
                } else {
                    self.function(Some(&format!("fn_global_{id}")), body, true);
                }
            }
        }
        self.function(name, program.ir(), false);
    }

    // Decreases bodies contain only Nat values. Copy the arguments before
    // rebinding env so neither the caller nor any predecessor slot is mutated.
    fn nat_loop(&mut self, id: u32, arity: usize, e: &Ir) {
        let mut body = String::new();
        self.nat_return(id, e, &mut body);
        let mut next = stage(id, arity);
        writeln!(self.out, "
static Value {next}(Arena *a, Slot *env, unsigned depth) {{
    if (!enter(a, &depth)) return (Value){{0}};
    Slot args[{arity}];
    for (size_t i = {arity}; i > 0; --i) {{
        args[i-1] = (Slot){{env->value, i > 1 ? &args[i-2] : NULL, 0}};
        env = env->outer;
    }}
    uint64_t pending = 0;
    for (;;) {{
        env = &args[{arity}-1];
{body}    }}
}}").unwrap();
        // Partial applications keep their original arena captures. Only
        // the saturated entry uses private, mutable stack slots.
        for i in (1..arity).rev() {
            let name = stage(id, i);
            writeln!(self.out, "
static Value {name}(Arena *a, Slot *env, unsigned depth) {{
    if (!enter(a, &depth)) return (Value){{0}};
    return (Value){{.kind=CLOSURE, .items=env, .code={next}}};
}}").unwrap();
            next = name;
        }
    }

    fn nat_return(&mut self, id: u32, e: &Ir, b: &mut String) {
        match e {
            Ir::NatCase { test, zero, succ } => {
                let n = self.expr(test, b);
                writeln!(b, "    if (!{n}.number) {{").unwrap();
                self.nat_return(id, zero, b);
                writeln!(b, "    }}
    Slot pred_{n} = {{{{.kind=NAT, .number={n}.number - 1}}, env, 0}};
    env = &pred_{n};").unwrap();
                self.nat_return(id, succ, b);
            }
            Ir::Succ(x) => {
                b.push_str("    if (pending == UINT64_MAX) { a->fault = OVERFLOW; return (Value){0}; }\n    ++pending;\n");
                self.nat_return(id, x, b);
            }
            Ir::Recur(target, x) if *target == id => {
                // Finish every RHS (including faults) before writing any slot.
                let values: Vec<_> = x.iter().map(|arg| self.expr(arg, b)).collect();
                for (i, value) in values.iter().enumerate() {
                    writeln!(b, "    args[{i}].value = {value};").unwrap();
                }
                b.push_str("    continue;\n");
            }
            _ => {
                let v = self.expr(e, b);
                writeln!(b, "    if (pending > UINT64_MAX - {v}.number) {{
        a->fault = OVERFLOW;
        return (Value){{0}};
    }}
    {v}.number += pending;
    return {v};").unwrap();
            }
        }
    }

    fn function(&mut self, name: Option<&str>, e: &Ir, closure: bool) {
        let mut body = String::new();
        let sig = if let Some(name) = name {
            format!("static Value {name}(Arena *a, Slot *env, unsigned depth)")
        } else {
            body.push_str("    Slot *env = NULL;\n");
            writeln!(body, "    unsigned depth = {};", super::FRAME_LIMIT).unwrap();
            "Value k1_run(Arena *a)".into()
        };
        body.push_str("    if (!enter(a, &depth)) return (Value){0};\n");
        body.push_str("    (void)env;\n");
        if let (true, Some(name), Ir::Call(f, x)) = (closure, name, e) {
            // Iter and Fold can build chains of closures with the same
            // code but different captures. Evaluate both operands against
            // the old env. Never overwrite a slot an escaping closure owns.
            body.push_str("    for (;;) {\n");
            let f = self.expr(f, &mut body);
            let x = self.expr(x, &mut body);
            writeln!(body, "    if ({f}.kind != CLOSURE || {f}.code != {name})
        return apply(a, {f}, {x}, depth);
    env = reserve(a, 1);
    if (!env) return (Value){{0}};
    *env = (Slot){{{x}, {f}.items, 0}};
    continue;
    }}").unwrap();
        } else {
            let result = self.expr(e, &mut body);
            writeln!(body, "    return {result};").unwrap();
        }
        writeln!(self.out, "\n{sig} {{\n{body}}}").unwrap();
    }

    // Sequence every effect in its own statement: C argument order is unspecified.
    fn expr(&mut self, e: &Ir, b: &mut String) -> String {
        use Ir::*;
        self.next += 1;
        let v = format!("v{}", self.next);
        let rhs = match e {
            Trap => "k1_trap()".into(),
            Unit => "(Value){0}".into(),
            Nat(n) => format!("(Value){{.kind=NAT, .number=UINT64_C({n})}}"),
            Local(i) => format!("env{}->value", "->outer".repeat(*i)),
            Succ(x) => {
                let x = self.expr(x, b);
                writeln!(b,"    if ({x}.number == UINT64_MAX) {{ a->fault = OVERFLOW; return (Value){{0}}; }}").unwrap();
                format!("(Value){{.kind=NAT, .number={x}.number + 1}}")
            }
            Global(id) => format!("(Value){{.kind=CLOSURE, .code=fn_global_{id}}}"),
            Lam(body) | Thunk(body) | Let(_, body) => {
                let name = format!("fn_{v}");
                self.function(Some(&name), body, matches!(e, Lam(_)));
                if let Let(x, _) = e {
                    let x = self.expr(x, b);
                    // A returned closure may retain this binding past the call.
                    writeln!(b, "    Slot *s_{v} = reserve(a, 1);").unwrap();
                    writeln!(b, "    if (!s_{v}) return (Value){{0}};").unwrap();
                    writeln!(b, "    *s_{v} = (Slot){{{x}, env, 0}};").unwrap();
                    format!("{name}(a, s_{v}, depth)")
                } else {
                    let kind = if matches!(e, Thunk(_)) { "THUNK" } else { "CLOSURE" };
                    format!("(Value){{.kind={kind}, .items=env, .code={name}}}")
                }
            }
            Call(f, x) => {
                let f = self.expr(f, b);
                let x = self.expr(x, b);
                format!("apply(a, {f}, {x}, depth)")
            }
            Force(f) => format!("k1_force(a, {}, depth)", self.expr(f, b)),
            Field(p, i) => format!("k1_field(a, {}, {i})", self.expr(p, b)),
            Proj(p, i) => format!("k1_proj(a, {}, {i}, depth)", self.expr(p, b)),
            Corec(fields) | Pair(fields) | Pack { fields, .. } => {
                let (kind, tag, rec) = match e {
                    Pack { tag, recursive, .. } => ("DATA", *tag, recursive.as_slice()),
                    Corec(_) => ("COREC", 0, &[][..]),
                    _ => ("PAIR", 0, &[][..]),
                };
                let n = fields.len();
                if n > 0 {
                    writeln!(
                        b,
                        "    Slot *s_{v} = reserve(a, {n});\n    if (!s_{v}) return (Value){{0}};"
                    )
                    .unwrap();
                    for (i, x) in fields.iter().enumerate() {
                        let x = self.expr(x, b);
                        let r = usize::from(rec.contains(&i));
                        writeln!(b, "    s_{v}[{i}] = (Slot){{{x}, NULL, {r}}};").unwrap();
                    }
                }
                let items = if n == 0 {
                    "NULL".into()
                } else {
                    format!("s_{v}")
                };
                format!("(Value){{.kind={kind}, .number={tag}, .items={items}, .length={n}}}")
            }
            Fold {
                first,
                arms,
                has_telescope,
                target,
            } => {
                // An erased proof binder may expose a trap. Evaluate only
                // the selected arm, in the original lexical environment.
                let mut names = Vec::new();
                for (i, arm) in arms.iter().enumerate() {
                    let name = format!("arm_{v}_{i}");
                    self.function(Some(&name), arm, false);
                    names.push(name);
                }
                let t = self.expr(target, b);
                let args = if names.is_empty() {
                    "NULL".into()
                } else {
                    format!("(Code[]){{{}}}", names.join(", "))
                };
                let n = names.len();
                // Recreate the arm table on resumption. A returned IH may
                // outlive the stack frame containing the original table.
                let resume = if *has_telescope {
                    let name = format!("resume_{v}");
                    writeln!(self.out, "
static Value {name}(Arena *a, Slot *env, unsigned depth) {{
    if (!enter(a, &depth)) return (Value){{0}};
    Slot *child = env->outer;
    Value x = child->value.kind == THUNK ? k1_force(a, child->value, depth)
                                         : apply(a, child->value, env->value, depth);
    if (a->fault) return (Value){{0}};
    return k1_fold(a, x, {first}, {args}, {n}, child->outer, depth, {name});
}}").unwrap();
                    name
                } else {
                    "NULL".into()
                };
                format!("k1_fold(a, {t}, {first}, {args}, {n}, env, depth, {resume})")
            }
            Recur(id, xs) => {
                // Outside result position we need the caller's continuation.
                // Re-enter the saturated function with the remaining depth.
                let mut outer = String::from("NULL");
                for x in xs {
                    let value = self.expr(x, b);
                    writeln!(b, "    Slot arg_{value} = {{{value}, {outer}, 0}};").unwrap();
                    outer = format!("&arg_{value}");
                }
                format!("{}(a, {outer}, depth)", stage(*id, xs.len()))
            }
            NatCase { test,zero,succ } => {
                let n = self.expr(test,b);
                writeln!(b,"    Value {v};\n    if (!{n}.number) {{").unwrap();
                let z = self.expr(zero,b);
                writeln!(b,"    {v} = {z};
    }} else {{
    Slot pred_{v} = {{{{.kind=NAT, .number={n}.number - 1}}, env, 0}};
    env = &pred_{v};").unwrap();
                let s = self.expr(succ,b);
                writeln!(b,"    {v} = {s};\n    env = pred_{v}.outer;\n    }}").unwrap();
                return v;
            }
            Iter { base, step, count } if super::predecessor(base, step) => {
                let n = self.expr(count, b);
                format!("(Value){{.kind=NAT, .number={n}.number ? {n}.number - 1 : 0}}")
            }
            Iter { base, step, count } => {
                let base = self.expr(base, b);
                let constant = super::constant_step(step);
                let step = self.expr(step, b);
                let count = self.expr(count, b);
                if constant {
                    writeln!(b, "    {count}.number = !!{count}.number;").unwrap();
                }
                format!("k1_iter(a, {base}, {step}, {count}, depth)")
            }
        };
        writeln!(b, "    Value {v} = {rhs};").unwrap();
        if matches!(e, Recur(..) | Let(..) | Field(..) | Force(..) | Proj(..) | Call(..) | Fold { .. } | Iter { .. }) {
            b.push_str("    if (a->fault) return (Value){0};\n");
        }
        v
    }
}
