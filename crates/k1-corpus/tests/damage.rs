//! Break library proofs at random and compare the two kernels' verdicts.
//! They may stop at different limits, but must never disagree. The fast
//! kernel accepting something the small one refuses would be a soundness bug.
#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
#[allow(dead_code)]
mod arena;
#[path = "../../k1-modules/src/files.rs"]
#[allow(dead_code)]
mod files;

use heather_k1::{Decl, Error, Expr, Node, Node::*, wire};
use heather_syntax_v2::parse_file;
use k1_arena::Arena;
use std::{fs, path::Path};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib");
const FUEL: u64 = 200_000;

/// Fixed seeds, so that a failure can be repeated.
struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as usize % n
    }
}
fn children(e: &Expr) -> Vec<Expr> {
    let mut out = vec![];
    e.map(&mut out, |out, x, _| { out.push(x.clone()); Ok(x.clone()) }, |_, l| Ok(l.clone())).unwrap();
    out
}
fn replace(e: &Expr, at: usize, new: &Expr) -> Expr {
    let mut i = 0;
    e.map(&mut i, |i, x, _| { *i += 1; Ok(if *i == at + 1 { new.clone() } else { x.clone() }) }, |_, l| Ok(l.clone())).unwrap().expr()
}
fn pick(mut e: Expr, rng: &mut Rng) -> Expr {
    loop {
        let xs = children(&e);
        if xs.is_empty() || rng.below(6) == 0 { return e; }
        e = xs[rng.below(xs.len())].clone();
    }
}
/// Change one place: an index, a number, a constant, or a whole subterm.
fn damage(e: &Expr, spare: &Expr, rng: &mut Rng) -> Expr {
    let xs = children(e);
    if !xs.is_empty() && rng.below(8) != 0 {
        let i = rng.below(xs.len());
        return replace(e, i, &damage(&xs[i], spare, rng));
    }
    let node: &Node = e;
    match (node, rng.below(4)) {
        (Var(i), 0 | 1) => Var(i + 1).expr(),
        (Var(i), 2) if *i > 0 => Var(i - 1).expr(),
        (Zero, 0 | 1) => NatLit(1).expr(),
        (NatLit(n), 0..=2) => NatLit(n + 1).expr(),
        (Const(c, ls), 0..=2) => Const(if rng.below(2) == 0 { c + 1 } else { c.saturating_sub(1) }, ls.clone()).expr(),
        (_, 0) if !xs.is_empty() => xs[rng.below(xs.len())].clone(),
        (_, 1) if xs.len() > 1 => {
            let (i, j) = (rng.below(xs.len()), rng.below(xs.len()));
            replace(&replace(e, i, &xs[j]), j, &xs[i])
        }
        _ => spare.clone(),
    }
}

fn compare(entry: &str, seed: u64, wanted: usize) {
    let root = Path::new(ROOT);
    let entry = root.join(entry);
    let mut module = arena::Module::default();
    let mut decls = vec![];
    for file in files::discover(&entry, Some(root), fs::read_to_string(&entry).unwrap()).unwrap() {
        let mut ast = parse_file(&file.text);
        ast.roots.drain(..file.imports.len());
        module.extend_with(&ast, |d| decls.push(d)).unwrap_or_else(|e| panic!("{}: {}", file.name, e.message));
    }
    let mut rng = Rng(seed);
    // Both hold the whole library, so a changed constant still exists.
    let small = module.env();
    let mut fast = Arena::from_wire(&wire::encode(&decls).unwrap(), wire::Limits::default(), true).unwrap();
    // Spread the attempts over the library.
    let defs: Vec<_> = decls.iter().filter_map(|d| match d {
        Decl::Def { univ_params, ty, body, .. } => Some((*univ_params, ty, body)),
        _ => None,
    }).collect();
    let limit = |r: &Result<(), Error>| matches!(r, Err(Error::Fuel | Error::Depth | Error::Overflow));
    let (mut accepted, mut refused, mut limits) = (0, 0, 0);
    for _ in 0..wanted {
        let (params, ty, body) = defs[rng.below(defs.len())];
        let spare = pick(if rng.below(2) == 0 { ty } else { body }.clone(), &mut rng);
        let (mut t, mut b) = (ty.clone(), body.clone());
        if rng.below(4) == 0 { t = damage(&t, &spare, &mut rng) } else { b = damage(&b, &spare, &mut rng) }
        // Typing this checks `t`, then `b` against it, and publishes nothing.
        let claim = App(Lam(t, Zero.expr()).expr(), b).expr();
        let old = small.infer(params, &claim, FUEL).map(|_| ());
        let mark = fast.checkpoint();
        let new = fast.import(&claim).and_then(|e| fast.whnf(params, e, FUEL)).map(|_| ());
        fast.rewind(mark).unwrap();
        if limit(&old) || limit(&new) { limits += 1; continue; }
        assert_eq!(old.is_ok(), new.is_ok(), "small {old:?}, fast {new:?}, seed {seed}: {claim:?}");
        if old.is_ok() { accepted += 1 } else { refused += 1 }
    }
    eprintln!("{}: both accept {accepted}, both refuse {refused}, limits {limits}", entry.display());
    // The test means little if nearly everything is refused or cut short.
    assert!(accepted * 20 > wanted && refused * 4 > wanted && limits * 4 < wanted);
}
fn run(entry: &'static str, seed: u64, wanted: usize) {
    std::thread::Builder::new().stack_size(128 << 20).spawn(move || compare(entry, seed, wanted)).unwrap().join().unwrap();
}
#[test]
fn numbers() { run("std/num/nat.hthr", 0x5eed_0001, 1500); }
#[test]
fn collections() { run("std/data.hthr", 0x5eed_0002, 800); }
