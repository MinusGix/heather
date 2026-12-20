use super::{Instant, Row, Suite, black_box};
use heather_elab_v2_arena::Module;
use heather_k1::Node::*;
use heather_syntax_v2::parse_file;
use std::fmt::Write;

// Set up the reference kernel outside the timed WHNF and simp queries.
pub(super) fn replay(src: &str) -> (Module, heather_k1::Env) {
    use heather_k1::wire;
    let mut module = Module::default();
    let mut batch = Vec::new();
    module.extend_with(&parse_file(src), |d| batch.push(d)).unwrap();
    let bytes = wire::encode(&module.reference_batch(0, &batch).unwrap()).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.len());
    (module, env)
}

fn parse(s: &mut Suite, name: &'static str, size: usize, src: String, count: usize) {
    let ast = parse_file(&src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors.first());
    assert_eq!(ast.roots.len(), count);
    let nodes = ast.decls.len() + ast.exprs.len() + ast.stmts.len() + ast.patterns.len();
    drop(ast);
    let row = s.bench(name, size, || parse_file(black_box(&src)));
    row.bytes = src.len();
    row.decls = count;
    row.nodes = nodes;
}

fn syntax(s: &mut Suite) {
    for n in [1000, 10000] {
        let src = (0..n)
            .map(|i| format!("fn f{i}(x: Nat) -> Nat {{ Succ(x) }}\n"))
            .collect();
        parse(s, "parse.flat", n, src, n);
    }
    // Stay below syntax-v2's 64-level recursion guard.
    let depth = 48;
    for (name, open, close) in [
        ("parse.expr", "(", " + 1)"),
        ("parse.type", "Nat -> ", ""),
        ("parse.app", "f(", ")"),
    ] {
        let term = format!("{}Nat{}", open.repeat(depth), close.repeat(depth));
        parse(s, name, depth, format!("axiom deep(): {term};"), 1);
    }
}

fn extend(s: &mut Suite, name: &'static str, size: usize, src: &str) {
    let ast = parse_file(src);
    s.bench(name, size, || {
        let mut module = Module::default();
        module.extend(black_box(&ast)).unwrap();
        module
    });
}

// Each argument introduces a contextual type meta under all n binders.
// The explicit version sends the same type directly to the identity.
fn telescope(s: &mut Suite, n: usize) {
    let join = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>().join(", ");
    let ty = |i| {
        if i == 0 {
            "Nat".into()
        } else {
            format!("Next(x{})", i - 1)
        }
    };
    let params = join(&|i| format!("implicit x{i}: {}", ty(i)));
    // Keep all n binders and identity calls, but bound the application
    // spine under the telescope to stay below the arena depth limit.
    let width = if n == 50 { n / 2 } else { n };
    let inputs = (0..width).map(|i| format!("v{i}: Nat")).collect::<Vec<_>>().join(", ");
    for (name, infer) in [("tele.explicit", false), ("tele.implicit", true)] {
        let args: Vec<_> = (0..n).map(|i| {
            if infer {
                format!("id(x{i})")
            } else {
                format!("@id({}, x{i})", ty(i))
            }
        }).collect();
        let mut calls = args.chunks(width).map(|xs| format!("consume({})", xs.join(", ")));
        let first = calls.next().unwrap();
        let (extra, body) = match calls.next() {
            Some(second) => ("axiom pairResult(a: Nat, b: Nat): Nat;", format!("pairResult({first}, {second})")),
            None => ("", first),
        };
        extend(
            s,
            name,
            n,
            &format!(
                "
            fn Next(n: Nat) -> Sort {{ Nat }}
            fn id(implicit A: Sort, x: A) -> A {{ x }}
            axiom consume({inputs}): Nat; {extra}
            fn wide({params}) -> Nat {{ {body} }}"
            ),
        );
    }
}

fn instances(s: &mut Suite, n: usize, shared: bool) {
    // Search runs newest first. Only the oldest candidate matches.
    // Nonmatching conclusions should fail before solving the premise.
    let mut src = String::from(
        "axiom Missing(): Sort; axiom C0(n: Nat): Sort;
        inst axiom first(): C0(0);
        axiom read(inst d: C0(0)): Nat;",
    );
    for i in 1..n {
        if !shared {
            writeln!(src, "axiom C{i}(n: Nat): Sort;").unwrap();
        }
        let head = if shared { 0 } else { i };
        writeln!(src, "inst axiom d{i}(inst p: Missing): C{head}({i});").unwrap();
    }
    let mut module = Module::default();
    module.extend(&heather_syntax_v2::parse_file(&src)).unwrap();
    let batch = if s.samples == 1 { 1 } else { 32 };
    let mut times = vec![];
    for i in 0..s.samples {
        let queries: String = (0..batch)
            .map(|j| format!("fn q{i}x{j}() -> Nat {{ read() }}\n"))
            .collect();
        let ast = parse_file(&queries);
        let start = Instant::now();
        module.extend(&ast).unwrap();
        times.push(start.elapsed());
        assert!(module.lookup(&format!("q{i}x0")).is_some());
    }
    times.sort_unstable();
    s.rows.push(Row {
        name: if shared {
            "instance.shared"
        } else {
            "instance.distinct"
        },
        size: n,
        us: times[s.samples / 2].as_secs_f64() * 1e6 / batch as f64,
        ..Row::default()
    });
}

pub fn run(s: &mut Suite) {
    syntax(s);
    for n in [10, 25, 50] {
        telescope(s, n);
    }
    for n in [10, 100, 500] {
        instances(s, n, false);
        instances(s, n, true);
    }

    const SELECT: &str = "fn Select(A: Sort, n: Nat) -> Sort {
        match n { Zero => A -> A, Succ(_) => A }
    }";
    let (m, env) = replay(SELECT);
    let term = Const(m.lookup("Select").unwrap(), vec![])
        .expr()
        .apps([Var(0).expr(), Zero.expr()]);
    let ctx = [Sort(heather_k1::LevelExpr::zero()).expr()];
    let reduce = || {
        env
            .whnf_in(0, &ctx, black_box(&term), 1_000_000)
            .unwrap()
    };
    assert!(matches!(*reduce(), Pi(..)));
    s.bench("open.whnf_in", 1, reduce);
    extend(
        s,
        "open.computed",
        1,
        &format!(
            "{SELECT}
        fn useIt(A: Sort, f: Select(A, 0), x: A) -> A {{ f(x) }}"
        ),
    );
    const ADD_ZERO: &str = "
        fn add(n: Nat, m: Nat) -> Nat {
            match n { Zero => m, Succ(k) => Succ(add(k, m)) }
        }
        theorem addZero(n: Nat): add(n, 0) == n {
            match n {
                Zero => Refl(),
                Succ(k, ih) => J(|y: Nat, p: add(k, 0) == y| Succ(add(k, 0)) == Succ(y), Refl(), ih),
            }
        }";
    extend(s, "open.match_J", 1, ADD_ZERO);
}
