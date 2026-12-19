use super::{Ir, Program};
use std::fmt::Write;

impl Program {
    /// Freestanding C99 translation unit. Call k1_run with a fresh Arena.
    /// Every call reserves one slot and each record reserves its field count.
    pub fn c99(&self) -> String {
        let mut gen_c = Emitter {
            out: include_str!("runtime.h").into(),
            next: 0,
        };
        gen_c.function("Value k1_run(Arena *a)", self.ir(), true);
        gen_c.out
    }
}

struct Emitter {
    out: String,
    next: usize,
}

impl Emitter {
    fn function(&mut self, sig: &str, e: &Ir, root: bool) {
        let mut body = String::new();
        if root {
            body.push_str("    Slot *env = NULL;\n");
            writeln!(body, "    unsigned depth = {};", super::FRAME_LIMIT).unwrap();
        }
        body.push_str("    if (!enter(a, &depth)) return (Value){0};\n");
        body.push_str("    (void)env;\n");
        let result = self.expr(e, &mut body);
        writeln!(self.out, "\n{sig} {{\n{body}    return {result};\n}}").unwrap();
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
            Lam(body) | Let(_, body) => {
                let name = format!("fn_{v}");
                self.function(
                    &format!("static Value {name}(Arena *a, Slot *env, unsigned depth)"),
                    body,
                    false,
                );
                if let Let(x, _) = e {
                    let x = self.expr(x, b);
                    // A returned closure may retain this binding past the call.
                    writeln!(b, "    Slot *s_{v} = reserve(a, 1);").unwrap();
                    writeln!(b, "    if (!s_{v}) return (Value){{0}};").unwrap();
                    writeln!(b, "    *s_{v} = (Slot){{{x}, env, 0}};").unwrap();
                    format!("{name}(a, s_{v}, depth)")
                } else {
                    format!("(Value){{.kind=CLOSURE, .items=env, .code={name}}}")
                }
            }
            Call(f, x) => {
                let f = self.expr(f, b);
                let x = self.expr(x, b);
                format!("apply(a, {f}, {x}, depth)")
            }
            Field(p, i) => format!("{}.items[{i}].value", self.expr(p, b)),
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
                    self.function(
                        &format!("static Value {name}(Arena *a, Slot *env, unsigned depth)"),
                        arm,
                        false,
                    );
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
    Value x = apply(a, child->value, env->value, depth);
    if (a->fault) return (Value){{0}};
    return k1_fold(a, x, {first}, {args}, {n}, child->outer, depth, {name});
}}").unwrap();
                    name
                } else {
                    "NULL".into()
                };
                format!("k1_fold(a, {t}, {first}, {args}, {n}, env, depth, {resume})")
            }
            Iter { base, step, count } => {
                let base = self.expr(base, b);
                let step = self.expr(step, b);
                let count = self.expr(count, b);
                format!("k1_iter(a, {base}, {step}, {count}, depth)")
            }
        };
        writeln!(b, "    Value {v} = {rhs};").unwrap();
        if matches!(e, Let(..) | Proj(..) | Call(..) | Fold { .. } | Iter { .. }) {
            b.push_str("    if (a->fault) return (Value){0};\n");
        }
        v
    }
}
