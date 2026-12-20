// Recognize operations by erased semantics, independent of source names.
// Returning None leaves the general closure/arena emitter in charge.
use crate::AbiType::{self, U64, U64Slice};
use crate::{Ir, Program};

fn lambdas(mut ir: &Ir, n: usize) -> Option<&Ir> {
    for _ in 0..n {
        let Ir::Lam(body) = ir else { return None };
        ir = body;
    }
    Some(ir)
}

// Iterating successor on the accumulator is checked addition.
fn addition(ir: &Ir) -> Option<(&Ir, &Ir)> {
    let Ir::Iter { base, step, count } = ir else { return None };
    match lambdas(step, 2)? {
        Ir::Succ(x) if **x == Ir::Local(0) => Some((base, count)),
        _ => None,
    }
}

pub(super) fn body(p: &Program, params: &[AbiType], overflow: &str) -> Option<String> {
    use Ir::*;
    let ir = lambdas(p.ir(), params.len())?;
    if params == [U64Slice] {
        let Fold { first: 2, arms, has_telescope: false, target } = ir else { return None };
        let [Nat(0), cons] = arms.as_slice() else { return None };
        if **target != Local(0) { return None }
        let step = lambdas(cons, 3)?;
        // Cons locals are IH, tail, head, in de Bruijn order.
        if matches!(step, Succ(x) if **x == Local(0)) {
            return Some("    return x0_len;\n".into());
        }
        let Call(f, acc) = step else { return None };
        let Call(g, head) = &**f else { return None };
        let Global(id) = **g else { return None };
        let (base, count) = addition(lambdas(p.globals.get(&id)?, 1)?)?;
        if **head != Local(2) || **acc != Local(0) || *base != Local(0) || *count != Local(1) {
            return None;
        }
        return Some(format!("    uint64_t sum = 0;
    while (x0_len) {{
        uint64_t item = x0[--x0_len];
        if (item > UINT64_MAX - sum) {{ {overflow} }}
        sum += item;
    }}
    return sum;\n"));
    }
    if !params.iter().all(|t| *t == U64) { return None }
    let scalar = |x: &Ir| match x {
        Nat(n) => Some(format!("UINT64_C({n})")),
        Local(i) if *i < params.len() => Some(format!("x{}", params.len() - 1 - i)),
        _ => None,
    };
    let mut code: String = (0..params.len()).map(|i| format!("    (void)x{i};\n")).collect();
    if let Some(x) = scalar(ir) {
        code.push_str(&format!("    return {x};\n"));
    } else {
        let (x, y) = if let Succ(x) = ir {
            (scalar(x)?, "UINT64_C(1)".into())
        } else {
            let (base, count) = addition(ir)?;
            (scalar(base)?, scalar(count)?)
        };
        code.push_str(&format!("    uint64_t lhs = {x}, rhs = {y};
    if (lhs > UINT64_MAX - rhs) {{ {overflow} }}
    return lhs + rhs;\n"));
    }
    Some(code)
}
