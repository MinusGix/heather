//! The optimizer of the native compiler runs inside the proofs, so its work is
//! counted in the kernel's steps. For a row of operations they grow with the
//! length of the row, and not with the number of ways to write it: `x + 1 + 2 + 3`
//! has one for each order of the numbers, and rules that turn each into the
//! others would find them all.
//!
//! For a rule that is new, or one that changes: add a row that the rule applies
//! to again and again.
use heather_k1::{Fuel, Node, wire};
use heather_k1_bench::library::{LIMITS, files, statements};
use k1_arena::Arena;
use std::{fmt::Write, path::Path};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

/// A row: its name, one more operation on `e` (with an odd number, one of four
/// variables, and the next of them), and the operations of the code for 16.
type Row = (&'static str, fn(&str, u32, char, char) -> String, u64);
const ROWS: &[Row] = &[
    // Numbers that meet. Two operations are left: the number, and one with it.
    ("plus", |e, n, _, _| format!("({e} + {n})"), 2),
    ("minus", |e, n, _, _| format!("({e} - {n})"), 2),
    ("plus_and_minus", |e, n, _, _| format!("(({e} + {n}) - {})", 3 * n), 2),
    ("times", |e, n, _, _| format!("({e} * {n})"), 2),
    ("both", |e, n, _, _| format!("({e} & {})", 255 - n), 2),
    ("either", |e, n, _, _| format!("({e} | {n})"), 2),
    ("differ", |e, n, _, _| format!("({e} ⊕ {n})"), 2),
    ("shift", |e, n, _, _| format!("({e} << {})", n % 3 + 1), 2),
    ("plus_and_times", |e, n, _, _| format!("(({e} + {n}) * {})", n + 2), 4),
    ("plus_and_shift", |e, n, _, _| format!("(({e} + {n}) * 4)"), 4),
    // A range says that the shift gives 0. So a number is known only after the sum was built.
    ("found_late", |e, n, y, _| format!("({n} + ({e} + (({y} & 31) >> 6)))"), 2),
    // Numbers with variables between them, so they have to go to the outside to meet.
    ("place", |e, n, y, _| format!("({e} + {y} * 8 + {n})"), 26),
    ("pairs", |e, n, y, _| format!("({e} + ({y} + {n}))"), 18),
    ("products", |e, n, y, _| format!("({e} + ({y} + {n}) * {})", n + 2), 50),
    ("hash", |e, n, y, _| format!("(({e} + {y}) * 31 + {n})"), 50),
    ("digits", |e, _, y, _| format!("({e} * 10 + ({y} - 48))"), 50),
    // `x - x / 10 * 10` mentions `x` twice, and has to be worth it however long the row before it is.
    // The large number of the product by which it divides is there once, for all of them.
    ("remainders", |e, _, y, _| format!("({e} % 10 + {y})"), 113),
    // Variables alone.
    ("sum", |e, _, y, _| format!("({e} + {y})"), 16),
    ("shared", |e, _, y, z| format!("(({e} & {y}) ⊕ (x & {z}))"), 36),
    ("mixed", |e, n, y, z| format!("((({e} & {y}) | ({y} & {z})) + {n})"), 64),
];
const LENGTHS: [usize; 3] = [4, 8, 16];

fn module() -> String {
    // `<<` finds another instance beside the imports of the compiler, so the functions come first.
    let mut out = String::from("import std::word;\nimport native::native::{ Native };\nimport native::read;\nimport native::forms;\nimport native::program;\n\
        import native::optimize::rounds;\nimport native::optimize::tools;\nimport native::optimize::standard;\n\n");
    let mut counts = String::new();
    for (name, more, _) in ROWS {
        for length in LENGTHS {
            let vars = ['y', 'z', 'u', 'v'];
            let row = (0..length).fold("x".to_owned(), |e, i| more(&e, 2 * i as u32 + 3, vars[i % 4], vars[(i + 1) % 4]));
            writeln!(out, "fn {name}_{length}(x, y, z, u, v: u64) → u64 {{ {row} }}\nfn {name}_{length}::native → Native({name}_{length}) {{ by read }}").unwrap();
            writeln!(counts, "    fn {name}_{length} → Nat {{ left({name}_{length}::native) }}").unwrap();
        }
    }
    out + "
namespace Native {
  namespace Rows {
    fn work(outs: Ways(), ts: Scope(), c: Code(outs, ts)) → Nat {
        match c {
            set(_, _, _, _, _) with (rest) => rest + 1,
            _ => 0
        }
    }
    fn left({ A: Sort }, { f: A }, n: NativeCode(A, f)) → Nat { let t = Optimize::usual_tools(usual_rules); work(_, _, Optimize::improved(_, t, 1, n.routine.ways, n.routine.params)(n.code)) }
" + &counts + "  }\n}\n"
}

fn steps() -> Vec<(u64, u64)> {
    let root = Path::new(ROOT);
    let file = root.join("target/optimizer_rows.hthr");
    std::fs::write(&file, module()).unwrap();
    let files = files::discover(&file, Some(&root.join("lib")), module()).unwrap();
    let built = heather_k1_modules::build_files(&root.join("target/k1-cache"), &files).unwrap_or_else(|e| panic!("{e}"));
    let linked = built.link(files.iter().map(|f| f.name.as_str())).unwrap();
    let limits = wire::Limits { nodes: 16_000_000, elements: 32_000_000, offsets: 16_000_000, ..LIMITS };
    let mut kernel = Arena::from_wire(&statements(&linked.decls), limits, true).unwrap();
    ROWS.iter().flat_map(|(name, ..)| LENGTHS.map(|length| format!("Native::Rows::{name}_{length}"))).map(|name| {
        let symbol = built.resolve(&files.last().unwrap().name, &name).unwrap().expect("declared above");
        let id = linked.symbols.iter().position(|s| *s == symbol).unwrap() as u32;
        let mut fuel = Fuel::new(100_000_000);
        let before = fuel.remaining();
        let value = kernel.evaluate(0, &[], &Node::Const(id, vec![]).expr(), &mut fuel).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let &Node::NatLit(value) = &*value else { panic!("{name} is no number: {value:?}") };
        (value, before - fuel.remaining())
    }).collect()
}

#[test]
fn a_row_twice_as_long_takes_twice_the_steps() {
    let found = heather_k1::nesting::deep(steps);
    let mut wrong = String::new();
    for ((name, _, left), row) in ROWS.iter().zip(found.chunks(3)) {
        let [(_, a), (_, b), (value, c)] = row else { unreachable!() };
        println!("{name:16} {a:>9} {b:>9} {c:>9} steps, {value} operations");
        // In line it would be 2.
        if (c - b) as f64 > 2.5 * (b - a) as f64 { writeln!(wrong, "{name}: {a}, {b} and {c} steps for 4, 8 and 16").unwrap() }
        if value != left { writeln!(wrong, "{name}: {value} operations are left of 16, and not {left}").unwrap() }
    }
    assert!(wrong.is_empty(), "{wrong}");
}
