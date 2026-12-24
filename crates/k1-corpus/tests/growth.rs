//! How the cost of a program grows with its size, counted in steps and bytes.
//!
//! Each case writes the same program at three sizes, each twice the last. The
//! counts are the same on every machine. So a case fails as soon as doubling
//! the size costs much more than it should, or the largest size costs more
//! than `growth.tsv` allows. After an intended change, write the new costs with
//! `GROWTH=write scripts/test -p heather-k1-corpus --test growth`.
#![forbid(unsafe_code)]

use heather_elab_v2_arena::Module;
use heather_k1_bench::{CASES, Case};
use heather_k1::{Decl, Env, Error, wire};
use heather_syntax_v2::parse_file;
use heather_k1_bench::library::{LIMITS, load, statements};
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
    // Each thread reserves a large stack. All cases at once came close to the 12 GiB of
    // address space that `scripts/test` allows, and sometimes went over it.
    let results: Vec<_> = heather_k1::nesting::deep(|| CASES.chunks(8).flat_map(|cases| std::thread::scope(|scope| {
        let running: Vec<_> = cases.iter().map(|c| heather_k1::nesting::spawn(scope, || measure(c))).collect();
        running.into_iter().map(|r| r.join().expect("a case failed")).collect::<Vec<_>>()
    })).collect());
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
