//! How the cost of a program grows with its size, counted in steps and bytes.
//!
//! Each case writes the same program at three sizes, each twice the last. The
//! counts are the same on every machine. So a case fails as soon as doubling
//! the size costs much more than it should, or the largest size costs more
//! than `growth.tsv` allows. After an intended change, write the new costs with
//! `GROWTH=write scripts/test -p heather-k1-corpus --test growth`.
#![forbid(unsafe_code)]

#[path = "support/statements.rs"]
mod library;

use heather_elab_v2_arena::Module;
use heather_k1::{Decl, Env, Error, wire};
use heather_syntax_v2::parse_file;
use library::{LIMITS, load, statements};
use std::{collections::BTreeMap, fmt::Write, fs};

const MEASURES: [&str; 4] = ["elaborator steps", "kernel steps", "small kernel steps", "bytes"];
type Cost = [u64; 4];
/// Twice the size may cost this much. That is a little over quadratic, since
/// many programs have a statement that grows as well as a proof.
const DOUBLING: f64 = 4.5;
/// How far a cost may rise over the one in `growth.tsv`.
const SLACK: f64 = 1.2;
/// Steps for one declaration in the small kernel, which has no fast sums.
/// A body that takes more costs this much, and is then assumed.
const SMALL: u64 = 10_000_000;
const TABLE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/growth.tsv");

fn join(n: usize, sep: &str, f: impl Fn(usize) -> String) -> String {
    (0..n).map(f).collect::<Vec<_>>().join(sep)
}

struct Case {
    name: &'static str,
    /// Library module that the program imports, if any.
    import: &'static str,
    /// The smallest size.
    size: usize,
    source: fn(usize) -> String,
    /// The issue about a case that grows too fast, and the measures that do.
    issue: Option<(&'static str, &'static [usize])>,
}
const fn case(name: &'static str, size: usize, source: fn(usize) -> String) -> Case {
    Case { name, import: "", size, source, issue: None }
}

/// `C0` to `Cn`, each with a law about the operation at the bottom.
fn classes(n: usize) -> String {
    let mut s = String::from("class C0<A> { add as +: A → A → A }\n");
    for i in 1..=n { writeln!(s, "class C{i}<A> extends C{}<A> {{ p{i}: ∀ x: A, x + x == x + x }}", i - 1).unwrap(); }
    s
}

const CASES: &[Case] = &[
    case("definitions", 200, |n| join(n, "\n", |i| match i {
        0 => "fn f0(x: Nat) → Nat { Succ(x) }".into(),
        _ => format!("fn f{i}(x: Nat) → Nat {{ f{}(Succ(x)) }}", i - 1),
    })),
    case("parameters", 10, |n| format!("fn first({}) → Nat {{ x0 }}\nfn call(y: Nat) → Nat {{ first({}) }}",
        join(n, ", ", |i| format!("x{i}: Nat")), join(n, ", ", |_| "y".into()))),
    case("implicit arguments", 10, |n| format!("fn same<A>(x: A, y: A) → A {{ x }}\nfn nest(x: Nat) → Nat {{ {}x{} }}",
        "same(".repeat(n), ", x)".repeat(n))),
    case("lets in a row", 200, |n| format!("fn lets(x0: Nat) → Nat {{ {} x{n} }}",
        join(n, " ", |i| format!("let x{} = Succ(x{i});", i + 1)))),
    Case { issue: Some(("small-kernel-repeats-shared-terms", &[2])), ..case("lets used twice", 3, |n| format!("fn pair(x: Nat, y: Nat) → Nat {{ x }}\nfn lets(x0: Nat) → Nat {{ {} x{n} }}",
        join(n, " ", |i| format!("let x{} = pair(x{i}, x{i});", i + 1)))) },
    case("record fields", 10, |n| format!("struct R {{ {} }}\nfn make(x: Nat) → R {{ R {{ {} }} }}\nfn last(r: R) → Nat {{ r.f{} }}",
        join(n, ", ", |i| format!("f{i}: Nat")), join(n, ", ", |i| format!("f{i}: x")), n - 1)),
    case("nested records", 5, |n| format!("struct R0 {{ x: Nat, p: x == x }}\n{}\nfn deep(r: R{n}) → Nat {{ r{}.x }}",
        join(n, "\n", |i| format!("struct R{} {{ parent: R{i}, q: parent == parent }}", i + 1)), ".parent".repeat(n))),
    case("class hierarchy", 5, classes),
    case("class literal", 4, |n| format!("{}inst fn all → C{n}<Nat> {{ C{n} {{ add: λ a b => a, {} }} }}", classes(n),
        join(n, ", ", |i| format!("p{}: λ a => Refl()", i + 1)))),
    case("constructors", 10, |n| format!("inductive T {{ {} }}\nfn code(t: T) → Nat {{ match t {{ {} }} }}",
        join(n, ", ", |i| format!("K{i}")), join(n, ", ", |i| format!("K{i} => {i}")))),
    Case { issue: Some(("match-arms-quadratic", &[0])), ..case("pairs of constructors", 4, |n| {
        let arms = join(n, ", ", |i| format!("K{i} => {i}"));
        format!("inductive T {{ {} }}\nfn code(s, t: T) → Nat {{ match s {{ {} }} }}",
            join(n, ", ", |i| format!("K{i}")), join(n, ", ", |i| format!("K{i} => match t {{ {arms} }}")))
    }) },
    case("mutual types", 5, |n| format!("mutual {{ inductive A {{ Leaf, {} }} inductive B {{ Tip, {} }} }}",
        join(n, ", ", |i| format!("A{i}(b: B)")), join(n, ", ", |i| format!("B{i}(a: A)")))),
    case("instances", 20, |n| format!("class Pick<A> {{ pick as +: A → A → A }}\n{}\nfn use(x: T0) → T0 {{ x + x }}",
        join(n, "\n", |i| format!("inductive T{i} {{ K{i} }}\ninst fn at{i} → Pick<T{i}> {{ Pick {{ pick: λ x y => x }} }}")))),
    case("instance depth", 5, |n| format!("axiom C0(A: Sort): Sort;\ninst axiom first(): C0(Nat);\n{}\naxiom read(inst d: C{n}(Nat)): Nat;\nfn query → Nat {{ read() }}",
        join(n, "\n", |i| format!("axiom C{0}(A: Sort): Sort;\ninst axiom d{i}(inst p: C{i}(Nat)): C{0}(Nat);", i + 1)))),
    case("sum of numbers", 10, |n| format!("fn sum(x: Nat) → Nat {{ {} }}", join(n, " + ", |_| "x".into()))),
    case("rw", 4, |n| format!("axiom a(n: Nat): Nat;\ntheorem t({}): a(0) == a({n}) {{ by rw({}) }}",
        join(n, ", ", |i| format!("h{i}: a({i}) == a({})", i + 1)), join(n, ", ", |i| format!("h{i}")))),
    case("simp", 4, |n| format!("axiom a(n: Nat): Nat;\ntheorem t({}): a(0) == a({n}) {{ by simp({}) }}",
        join(n, ", ", |i| format!("h{i}: a({i}) == a({n})")), join(n, ", ", |i| format!("h{i}")))),
    Case { issue: Some(("small-kernel-repeats-shared-terms", &[2])), ..case("omega", 4, |n| format!("theorem t(x0: Nat, {}): x0 <= x{n} {{ by omega }}",
        join(n, ", ", |i| format!("x{0}: Nat, h{i}: x{i} <= x{0}", i + 1)))) },
    case("ring", 2, |n| format!("theorem t({}: Nat): {} == {} {{ by ring }}",
        join(n + 1, ", ", |i| format!("x{i}")), join(n + 1, " + ", |i| format!("x{i}")), join(n + 1, " + ", |i| format!("x{}", n - i)))),
    Case { import: "std/order.hthr", ..case("calc", 4, |n| format!("axiom a(n: Nat): Nat;\ntheorem t({}): a(0) == a({n}) {{ calc {{ {} }} }}",
        join(n, ", ", |i| format!("h{i}: a({i}) == a({})", i + 1)),
        join(n, ", ", |i| match i { 0 => "a(0) == a(1) := h0".into(), _ => format!("== a({}) := h{i}", i + 1) }))) },
    Case { import: "std/data/bitvec/core.hthr", ..case("word arithmetic", 50, |n| format!("fn f(a0, a1: BitVec(64)) → BitVec(64) {{ {} a{} }}",
        join(n, " ", |i| format!("let a{} = BitVec::add(a{}, a{i});", i + 2, i + 1)), n + 1)) },
    Case { import: "std/data/bitvec/core.hthr", ..case("choices in a row", 50, |n| format!("fn f(a0, a1: BitVec(64)) → BitVec(64) {{ {} a{} }}",
        join(n, " ", |i| format!("let a{2} = match BitVec::unsigned_lt_bit(a{1}, a{0}) {{ true => BitVec::add(a{0}, a{1}), false => a{0} }};", i, i + 1, i + 2)), n + 1)) },
    Case { import: "std/tactic/bv_decide.hthr", ..case("bv_decide", 4, |n|
        format!("theorem t(x, y: BitVec({n})): BitVec::add(x, y) == BitVec::add(y, x) {{ by bv_decide }}")) },
];

/// Costs at the sizes n, 2n and 4n. Each program has a namespace of its own.
fn measure(case: &Case) -> [Cost; 3] {
    let (mut module, mut env) = (Module::with_interning(true), Env::default());
    if !case.import.is_empty() {
        let (library, decls) = load(case.import);
        (module, env) = (library, wire::replay(&statements(&decls), LIMITS).unwrap());
    }
    std::array::from_fn(|k| {
        let n = case.size << k;
        let source = format!("namespace Size{n} {{\n{}\n}}", (case.source)(n));
        let fail = |e: String| -> ! { panic!("{} at size {n}: {e}\n{source}", case.name) };
        let ast = parse_file(&source);
        if let Some(e) = ast.errors.first() { fail(e.describe(&source)) }
        let (before, start, mut batch) = (module.steps(), module.len(), vec![]);
        if let Err(e) = module.extend_with(&ast, |d| batch.push(d)) { fail(e.message.clone()) }
        let after = module.steps();
        let decls = module.reference_batch(start, &batch).unwrap();
        let mut small = 0;
        for d in &decls {
            let mut left = SMALL;
            match env.check_metered(d, &mut left) {
                Ok(_) => { env.add(d, SMALL).unwrap(); }
                Err(Error::Fuel) => {
                    left = 0;
                    let Decl::Def { univ_params, ty, .. } = d else { fail("a data type takes too long".into()) };
                    env.add(&Decl::Axiom { univ_params: *univ_params, ty: ty.clone() }, SMALL).unwrap();
                }
                Err(e) => fail(format!("in the small kernel: {e:?}")),
            }
            small += SMALL - left;
        }
        [after.0 - before.0, after.1 - before.1, small, wire::encode(&decls).unwrap().len() as u64]
    })
}

#[test]
fn growth() {
    let results: Vec<_> = heather_k1::nesting::deep(|| std::thread::scope(|scope| {
        let running: Vec<_> = CASES.iter().map(|c| heather_k1::nesting::spawn(scope, || measure(c))).collect();
        running.into_iter().map(|r| r.join().expect("a case failed")).collect()
    }));
    let text = fs::read_to_string(TABLE).unwrap_or_default();
    let allowed: BTreeMap<&str, Vec<u64>> = text.lines().skip(1).filter_map(|line| {
        let (name, costs) = line.split_once('\t')?;
        Some((name, costs.split('\t').map(|x| x.parse().unwrap()).collect()))
    }).collect();
    let (mut table, mut wrong) = (format!("case and size\t{}\n", MEASURES.join("\t")), String::new());
    let write = std::env::var_os("GROWTH").is_some();
    for (case, [_, half, full]) in CASES.iter().zip(&results) {
        let name = format!("{}, {}", case.name, case.size * 4);
        writeln!(table, "{name}\t{}", full.map(|x| x.to_string()).join("\t")).unwrap();
        let mut row = format!("{name:<28}");
        for (m, what) in MEASURES.iter().enumerate() {
            let ratio = full[m] as f64 / half[m].max(1) as f64;
            write!(row, " {:>9} ×{ratio:<5.1}", full[m]).unwrap();
            let known = case.issue.is_some_and(|(_, measures)| measures.contains(&m));
            if ratio > DOUBLING && !known {
                writeln!(wrong, "{name}: twice the size takes {ratio:.1} times the {what}").unwrap();
            }
            if ratio <= DOUBLING && known {
                writeln!(wrong, "{name}: the {what} no longer grow too fast. Take out the issue {}", case.issue.unwrap().0).unwrap();
            }
            match allowed.get(name.as_str()) {
                _ if write => {}
                None => { writeln!(wrong, "{name}: not in growth.tsv").unwrap(); break }
                Some(old) if full[m] as f64 > old[m] as f64 * SLACK =>
                    writeln!(wrong, "{name}: {what} went from {} to {}", old[m], full[m]).unwrap(),
                Some(_) => {}
            }
        }
        eprintln!("{row}");
    }
    if write { fs::write(TABLE, table).unwrap() }
    assert!(wrong.is_empty(), "\n{wrong}");
}
