//! Break library proofs at random and compare the two kernels' verdicts.
//! They may stop at different limits, but must never disagree. The fast
//! kernel accepting something the small one refuses would be a soundness bug.
#![forbid(unsafe_code)]

use heather_elab_v2_arena::Module;
use heather_k1_bench::library::{LIMITS, extend, files, load, statements};
use heather_k1::{Decl, Env, Error, Expr, Node, Node::*, wire};
use heather_syntax_v2::parse_file;
use k1_arena::Arena;
use std::{collections::HashMap, fs, path::Path};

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

fn fast_kernel(decls: &[Decl]) -> Arena { Arena::from_wire(&statements(decls), LIMITS, true).unwrap() }
fn kernels(decls: &[Decl]) -> Pair {
    Pair { small: wire::replay(&statements(decls), LIMITS).unwrap(), fast: fast_kernel(decls) }
}

fn compare(entry: &str, seed: u64, wanted: usize) {
    let (_, decls) = load(entry);
    let mut rng = Rng(seed);
    // Both hold the whole library, so a changed constant still exists.
    let Pair { small, mut fast } = kernels(&decls);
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
    eprintln!("{entry}: both accept {accepted}, both refuse {refused}, limits {limits}");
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

// The fast kernel gives a definition a shortcut once some equations hold.
// Getting one for a definition that means something else would be a
// soundness bug, so compare answers with the kernel that has no shortcuts.

/// A closed result written out in full: numbers, or constructors on numbers.
fn answer(e: &Expr, whnf: &mut impl FnMut(&Expr) -> Expr) -> String {
    let mut e = whnf(e);
    let mut n = 0;
    while let Succ(x) = &*e {
        n += 1;
        e = whnf(x);
    }
    match &*e {
        Zero => n.to_string(),
        NatLit(m) => (n + m).to_string(),
        Nat => "Nat".into(),
        _ => {
            let (head, args) = e.spine();
            let Const(c, _) = &**head else { panic!("open result {e:?}") };
            let args: Vec<_> = args.iter().map(|x| answer(x, whnf)).collect();
            format!("{c}({})", args.join(","))
        }
    }
}
fn call(f: u32, xs: &[u64]) -> Expr {
    Const(f, vec![]).expr().apps(xs.iter().map(|&n| NatLit(n).expr()))
}
fn relink(e: &Expr, ids: &HashMap<u32, u32>) -> Expr {
    if let Const(c, ls) = &**e {
        return Const(*ids.get(c).unwrap_or(c), ls.clone()).expr();
    }
    e.map(&mut (), |(), x, _| Ok(relink(x, ids)), |_, l| Ok(l.clone())).unwrap().expr()
}

struct Pair { small: Env, fast: Arena }
impl Pair {
    fn add(&mut self, params: u16, ty: &Expr, body: &Expr) -> Option<u32> {
        let d = Decl::Def { univ_params: params, ty: ty.clone(), body: body.clone(), reducible: true };
        let old = self.small.add(&d, FUEL);
        let new = (|| {
            let (t, b) = (self.fast.import(ty)?, self.fast.import(body)?);
            self.fast.add(params, k1_arena::check::Decl::Def(t, b), FUEL)
        })();
        assert_eq!(old.is_ok(), new.is_ok(), "small {old:?}, fast {new:?}: {body:?}");
        assert!(old.is_err() || old.as_ref().unwrap().start == new.unwrap());
        old.ok().map(|ids| ids.start)
    }
    /// Compare on numbers below the limits, one for each argument.
    fn agree(&mut self, f: u32, below: [u64; 2]) {
        for i in 0..below[0] * below[1] {
            let e = if below[1] == 1 { call(f, &[i]) } else { call(f, &[i / below[1], i % below[1]]) };
            self.agree_on(&e);
        }
    }
}

/// The kernel ID of primitive `*` on `Nat`.
fn times(module: &Module) -> u32 {
    module.operations().expect("no Nat arithmetic")[1]
}

fn damaged_shortcuts(seed: u64, wanted: usize) {
    let (module, decls) = load("std/data/bitvec/core.hthr");
    let mut both = kernels(&decls);
    let times = times(&module);
    let lookup = |name: &str| if name == "*" { Some(times) } else { module.lookup(name) };
    for name in ["*", "pow", "Nat::divmod", "BitVec::digit"] {
        assert!(both.fast.shortcut(lookup(name).unwrap()), "`{name}` is slow");
    }
    let mut rng = Rng(seed);
    let (mut kept, mut lost, mut refused) = (0, 0, 0);
    let groups: [&[&str]; 4] = [&["*"], &["pow"], &["Nat::le_bool", "Nat::DivMod::quot", "Nat::DivMod::rem", "Nat::divmod_step", "Nat::divmod"],
        &["BitVec::advance_digit", "BitVec::digit"]];
    for round in 0..wanted {
        let group = groups[round % 4];
        let victim = rng.below(group.len());
        let mut ids = HashMap::new();
        let ok = group.iter().enumerate().all(|(i, name)| {
            let id = lookup(name).unwrap_or_else(|| panic!("no `{name}`"));
            let entry = both.small.decl(id).unwrap();
            let heather_k1::Kind::Def(body) = &entry.kind else { panic!("`{name}` isn't a definition") };
            let (params, ty, mut body) = (entry.univ_params, relink(&entry.ty, &ids), relink(body, &ids));
            if i == victim {
                let spare = pick(body.clone(), &mut rng);
                body = damage(&body, &spare, &mut rng);
            }
            both.add(params, &ty, &body).map(|new| ids.insert(id, new)).is_some()
        });
        if !ok { refused += 1; continue }
        // Compare either way. Most damaged definitions lose the shortcut.
        let last = both.small.len() as u32 - 1;
        // The small kernel counts, so powers have to stay small, even when
        // damage makes one the exponent of another.
        both.agree(last, [[9, 8], [3, 4], [9, 8], [12, 1]][round % 4]);
        if both.fast.shortcut(last) { kept += 1 } else { lost += 1 }
    }
    eprintln!("still fast {kept}, no longer fast {lost}, refused {refused}");
    assert!(kept * 50 > wanted && lost * 30 > wanted);
}
#[test]
fn shortcuts_survive_damage() {
    std::thread::Builder::new().stack_size(128 << 20).spawn(|| damaged_shortcuts(0x5eed_0003, 1200)).unwrap().join().unwrap();
}

#[test]
fn near_misses_get_no_shortcut() {
    let (mut module, mut decls) = load("std/data/bitvec/core.hthr");
    let mut fast = |src: &str| {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty(), "{src}: {:?}", ast.errors);
        extend(&mut module, &ast, &mut decls).unwrap_or_else(|e| panic!("{src}: {e}"));
        let db = fast_kernel(&decls);
        db.shortcut(module.len() as u32 - 1)
    };
    for (fits, src) in [
        (true, "fn mul_again(a, b: Nat) -> Nat { match a { Zero => 0, Succ(k) with (ih) => b + ih } }"),
        (false, "fn mul_plus_one(a, b: Nat) -> Nat { match a { Zero => 1, Succ(k) with (ih) => b + ih } }"),
        (false, "fn mul_step_off(a, b: Nat) -> Nat { match a { Zero => 0, Succ(k) with (ih) => Succ(b + ih) } }"),
        // Right for every number anyone would try.
        (false, "fn mul_until(a, b: Nat) -> Nat { match a { Zero => 0, Succ(k) with (ih) => Bool::select(Nat::le_bool(1000000, k), 0, b + ih) } }"),
        (false, "fn mul_unless(a, b: Nat) -> Nat { match a { Zero => 0, Succ(k) with (ih) => Bool::select(Nat::eq_bool(b, 1000000), 0, b + ih) } }"),
        (true, "fn pow_again(a, n: Nat) -> Nat { match n { Zero => 1, Succ(k) with (ih) => ih * a } }"),
        (true, "fn pow_turned(a, n: Nat) -> Nat { match n { Zero => 1, Succ(k) with (ih) => a * ih } }"),
        (false, "fn pow_first(n, a: Nat) -> Nat { match n { Zero => 1, Succ(k) with (ih) => ih * a } }"),
        (false, "fn pow_of_zero(a, n: Nat) -> Nat { match n { Zero => 0, Succ(k) with (ih) => ih * a } }"),
        (false, "fn pow_plus(a, n: Nat) -> Nat { match n { Zero => 1, Succ(k) with (ih) => ih + a } }"),
        (false, "fn pow_square(a, n: Nat) -> Nat { match n { Zero => 1, Succ(k) with (ih) => ih * ih } }"),
        (false, "fn pow_until(a, n: Nat) -> Nat { match n { Zero => 1, Succ(k) with (ih) => Bool::select(Nat::le_bool(1000000, k), ih, ih * a) } }"),
        (false, "fn mul_off(a, b: Nat) -> Nat { match a { Zero => 0, Succ(k) with (ih) => Succ(b + ih) } }
         fn pow_off(a, n: Nat) -> Nat { match n { Zero => 1, Succ(k) with (ih) => mul_off(ih, a) } }"),
        (true, "fn divmod_again(n, d: Nat) -> Nat::DivMod { match n { Zero => Nat::DivMod::mk(0, 0), Succ(k) with (ih) =>
            match d { Zero => Nat::DivMod::mk(0, Succ(k)), Succ(p) => Nat::divmod_step(p, ih) } } }"),
        (false, "fn divmod_late(n, d: Nat) -> Nat::DivMod { match n { Zero => Nat::DivMod::mk(0, 0), Succ(k) with (ih) =>
            match d { Zero => Nat::DivMod::mk(0, Succ(k)), Succ(p) => Nat::divmod_step(Succ(p), ih) } } }"),
        (false, "fn divmod_by_zero(n, d: Nat) -> Nat::DivMod { match n { Zero => Nat::DivMod::mk(0, 0), Succ(k) with (ih) =>
            match d { Zero => Nat::DivMod::mk(Succ(k), 0), Succ(p) => Nat::divmod_step(p, ih) } } }"),
        (false, "fn divmod_swapped(n, d: Nat) -> Nat::DivMod { match n { Zero => Nat::DivMod::mk(0, 0), Succ(k) with (ih) =>
            match d { Zero => Nat::DivMod::mk(0, Succ(k)), Succ(p) =>
                Bool::select(Nat::le_bool(Nat::DivMod::rem(ih), p), Nat::DivMod::mk(Succ(Nat::DivMod::quot(ih)), 0), Nat::DivMod::mk(Nat::DivMod::quot(ih), Succ(Nat::DivMod::rem(ih)))) } } }"),
        (false, "fn divmod_until(n, d: Nat) -> Nat::DivMod { match n { Zero => Nat::DivMod::mk(0, 0), Succ(k) with (ih) =>
            match d { Zero => Nat::DivMod::mk(0, Succ(k)), Succ(p) => Bool::select(Nat::le_bool(1000000, k), ih, Nat::divmod_step(p, ih)) } } }"),
        // Each breaks one of the equations for the comparison inside.
        (false, "fn divmod_same(n, d: Nat) -> Nat::DivMod { match n { Zero => Nat::DivMod::mk(0, 0), Succ(k) with (ih) =>
            match d { Zero => Nat::DivMod::mk(0, Succ(k)), Succ(p) =>
                Bool::select(Nat::eq_bool(p, Nat::DivMod::rem(ih)), Nat::DivMod::mk(Succ(Nat::DivMod::quot(ih)), 0), Nat::DivMod::mk(Nat::DivMod::quot(ih), Succ(Nat::DivMod::rem(ih)))) } } }"),
        (false, "fn early(p, r: Nat) -> Bool { match p generalizing (r) { Zero => true, Succ(k) with (ih) =>
            match r { Zero => Nat::le_bool(1, k), Succ(j) => ih(j) } } }
         fn divmod_early(n, d: Nat) -> Nat::DivMod { match n { Zero => Nat::DivMod::mk(0, 0), Succ(k) with (ih) =>
            match d { Zero => Nat::DivMod::mk(0, Succ(k)), Succ(p) =>
                Bool::select(early(p, Nat::DivMod::rem(ih)), Nat::DivMod::mk(Succ(Nat::DivMod::quot(ih)), 0), Nat::DivMod::mk(Nat::DivMod::quot(ih), Succ(Nat::DivMod::rem(ih)))) } } }"),
        (false, "fn divmod_double(n, d: Nat) -> Nat::DivMod { match n { Zero => Nat::DivMod::mk(0, 0), Succ(k) with (ih) =>
            match d { Zero => Nat::DivMod::mk(0, Succ(k)), Succ(p) =>
                Bool::select(Nat::le_bool(p + p, Nat::DivMod::rem(ih)), Nat::DivMod::mk(Succ(Nat::DivMod::quot(ih)), 0), Nat::DivMod::mk(Nat::DivMod::quot(ih), Succ(Nat::DivMod::rem(ih)))) } } }"),
        (false, "fn divmod_keep(n, d: Nat) -> Nat::DivMod { match n { Zero => Nat::DivMod::mk(0, 0), Succ(k) with (ih) =>
            match d { Zero => Nat::DivMod::mk(0, Succ(k)), Succ(p) =>
                Bool::select(Nat::le_bool(p, Nat::DivMod::rem(ih)), Nat::DivMod::mk(Succ(Nat::DivMod::quot(ih)), Nat::DivMod::rem(ih)), Nat::DivMod::mk(Nat::DivMod::quot(ih), Succ(Nat::DivMod::rem(ih)))) } } }"),
        (false, "fn divmod_reset(n, d: Nat) -> Nat::DivMod { match n { Zero => Nat::DivMod::mk(0, 0), Succ(k) with (ih) =>
            match d { Zero => Nat::DivMod::mk(0, Succ(k)), Succ(p) =>
                Bool::select(Nat::le_bool(p, Nat::DivMod::rem(ih)), Nat::DivMod::mk(Succ(Nat::DivMod::quot(ih)), 0), Nat::DivMod::mk(Nat::DivMod::quot(ih), 0)) } } }"),
        // The step takes the remainder apart, and compares nothing.
        (false, "fn divmod_split(n, d: Nat) -> Nat::DivMod { match n { Zero => Nat::DivMod::mk(0, 0), Succ(k) with (ih) =>
            match d { Zero => Nat::DivMod::mk(0, Succ(k)), Succ(p) => match Nat::DivMod::rem(ih) {
                Zero => Nat::DivMod::mk(Succ(Nat::DivMod::quot(ih)), 0), Succ(j) => Nat::DivMod::mk(Nat::DivMod::quot(ih), Succ(Succ(j))) } } } }"),
        // Right, but a step has an answer before it knows the last one.
        (false, "fn divmod_apart(n, d: Nat) -> Nat::DivMod { match n { Zero => Nat::DivMod::mk(0, 0), Succ(k) with (ih) =>
            match d { Zero => Nat::DivMod::mk(0, Succ(k)), Succ(p) =>
                Nat::DivMod::mk(Bool::select(Nat::le_bool(p, Nat::DivMod::rem(ih)), Succ(Nat::DivMod::quot(ih)), Nat::DivMod::quot(ih)), Bool::select(Nat::le_bool(p, Nat::DivMod::rem(ih)), 0, Succ(Nat::DivMod::rem(ih)))) } } }"),
        (false, "fn digit_up(x: Nat) -> Pair<Nat, Bool> { match x { Zero => Pair::mk(0, false), Succ(k) with (ih) =>
            Bool::select(ih.snd, Pair::mk(ih.fst, false), Pair::mk(Succ(ih.fst), true)) } }"),
        (false, "fn digit_stuck(x: Nat) -> Pair<Nat, Bool> { match x { Zero => Pair::mk(0, false), Succ(k) with (ih) => ih } }"),
        (false, "fn digit_until(x: Nat) -> Pair<Nat, Bool> { match x { Zero => Pair::mk(0, false), Succ(k) with (ih) =>
            Bool::select(Nat::le_bool(1000000, k), ih, Bool::select(ih.snd, Pair::mk(Succ(ih.fst), false), Pair::mk(ih.fst, true))) } }"),
        // Says "even" for odd numbers, which is just another name for the bit.
        (true, "fn digit_flipped(x: Nat) -> Pair<Nat, Bool> { match x { Zero => Pair::mk(0, true), Succ(k) with (ih) =>
            Bool::select(ih.snd, Pair::mk(ih.fst, false), Pair::mk(Succ(ih.fst), true)) } }"),
        // Tagged two-constructor form (`HalfStep`) and near-misses.
        (true, "fn digit_half_step(x: Nat) -> BitVec::HalfStep { match x { Zero => BitVec::HalfStep::Even(0), Succ(k) with (ih) => BitVec::advance_digit(ih) } }"),
        (true, "fn digit_half_flipped(x: Nat) -> BitVec::HalfStep { match x { Zero => BitVec::HalfStep::Odd(0), Succ(k) with (ih) =>
            match ih { BitVec::HalfStep::Even(q) => BitVec::HalfStep::Odd(Succ(q)), BitVec::HalfStep::Odd(q) => BitVec::HalfStep::Even(q) } } }"),
        (false, "fn digit_half_up(x: Nat) -> BitVec::HalfStep { match x { Zero => BitVec::HalfStep::Even(0), Succ(k) with (ih) =>
            match ih { BitVec::HalfStep::Even(q) => BitVec::HalfStep::Odd(Succ(q)), BitVec::HalfStep::Odd(q) => BitVec::HalfStep::Even(q) } } }"),
        (false, "fn digit_half_stuck(x: Nat) -> BitVec::HalfStep { match x { Zero => BitVec::HalfStep::Even(0), Succ(k) with (ih) => ih } }"),
        (false, "fn digit_half_until(x: Nat) -> BitVec::HalfStep { match x { Zero => BitVec::HalfStep::Even(0), Succ(k) with (ih) =>
            Bool::select(Nat::le_bool(1000000, k), ih, BitVec::advance_digit(ih)) } }"),
        (false, "fn digit_half_same_ctor(x: Nat) -> BitVec::HalfStep { match x { Zero => BitVec::HalfStep::Even(0), Succ(k) with (ih) =>
            match ih { BitVec::HalfStep::Even(q) => BitVec::HalfStep::Even(Succ(q)), BitVec::HalfStep::Odd(q) => BitVec::HalfStep::Even(Succ(q)) } } }"),
    ] {
        assert_eq!(fast(src), fits, "{src}");
    }
}

/// Operations on numbers that end in an unknown. A division stops after one step.
#[test]
fn stuck_operations_agree() {
    let (mut module, mut decls) = load("std/num/nat.hthr");
    for (i, (equal, left, right)) in [
        (true, "Nat::divmod(40 + x, 7)", "Nat::divmod(Succ(39 + x), 7)"),
        (true, "Nat::divmod(40 + x, 7)", "Nat::divmod_step(6, Nat::divmod(39 + x, 7))"),
        (true, "Nat::divmod(3 + x, 7)", "Nat::divmod_step(6, Nat::divmod_step(6, Nat::divmod_step(6, Nat::divmod(x, 7))))"),
        (true, "Nat::divmod(3 + x, 1)", "Nat::DivMod::mk(Succ(Nat::DivMod::quot(Nat::divmod(2 + x, 1))), 0)"),
        (true, "Nat::divmod(3 + x, Succ(Succ(y)))", "Nat::divmod_step(Succ(y), Nat::divmod(2 + x, Succ(Succ(y))))"),
        (true, "Nat::divmod(3 + x, 0)", "Nat::DivMod::mk(0, 3 + x)"),
        (true, "Nat::DivMod::rem(Nat::divmod(Nat::DivMod::quot(Nat::divmod(40 + x, 7)), 7))", "Nat::DivMod::rem(Nat::divmod(Nat::DivMod::quot(Nat::divmod(Succ(39 + x), 7)), 7))"),
        (false, "Nat::divmod(40 + x, 7)", "Nat::divmod(39 + x, 7)"),
        (false, "Nat::divmod(40 + x, 7)", "Nat::divmod(40 + y, 7)"),
        (false, "Nat::divmod(40 + x, 7)", "Nat::divmod(40 + x, 8)"),
        (false, "Nat::DivMod::rem(Nat::divmod(7 + x, 7))", "Nat::DivMod::rem(Nat::divmod(x, 7))"),
        // Only the start of one number is known.
        (true, "Nat::divmod(7, 3 + y)", "Nat::divmod_step(2 + y, Nat::divmod(6, 3 + y))"),
        (true, "Nat::divmod(0, 3 + y)", "Nat::DivMod::mk(0, 0)"),
        (false, "Nat::divmod(7, 3 + y)", "Nat::divmod(7, 3)"),
        (false, "Nat::divmod(x, 3 + y)", "Nat::divmod(x, 3)"),
        (true, "2 * (3 + y)", "(3 + y) + 1 * (3 + y)"),
        (true, "(2 + x) * 3", "3 + (1 + x) * 3"),
        (false, "2 * (3 + y)", "6"),
        (false, "(2 + x) * 3", "6"),
        (false, "2 ^ (3 + y)", "8"),
        (false, "(2 + x) ^ 3", "8"),
        (true, "pow(0, 0)", "1"),
        (false, "pow(0, y)", "0"),
    ].into_iter().enumerate() {
        let src = format!("theorem stuck{i}(x, y: Nat): {left} == {right} {{ Refl() }}");
        let ast = parse_file(&src);
        assert!(ast.errors.is_empty(), "{src}: {:?}", ast.errors);
        assert_eq!(extend(&mut module, &ast, &mut decls).is_ok(), equal, "{src}");
    }
    // The small kernel takes every step.
    kernels(&decls);
}

/// The library's words, without the small kernel, which has no fast sums.
fn words() -> Module {
    let entry = Path::new(ROOT).join("std/data/bitvec/core.hthr");
    let mut module = Module::default();
    for file in files::discover(&entry, Some(Path::new(ROOT)), fs::read_to_string(&entry).unwrap()).unwrap() {
        let mut ast = parse_file(&file.text);
        ast.roots.drain(..file.imports.len());
        module.enter(&file.name);
        module.extend(&ast).unwrap_or_else(|e| panic!("{}: {}", file.name, e.message));
    }
    module
}

/// The elaborator has its own evaluator, and hands expensive sums to the kernel.
#[test]
fn sums_in_types() {
    let mut module = words();
    let mut check = |src: &str| {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty(), "{src}: {:?}", ast.errors);
        module.extend(&ast).map_err(|e| e.message)
    };
    check("axiom unknown: Nat;
        fn width_of({ n: Nat }, x: BitVec(n)) -> Nat { n }
        fn first_of({ n: Nat }, x, y: BitVec(n)) -> BitVec(n) { x }").unwrap();
    for (i, (from, to)) in [
        ("mod(255, 256)", "255"),
        ("pow(2, 20)", "1048576"),
        ("pow(2, 80)", "0x1_0000_0000_0000_0000_0000"),
        ("div(256, 8)", "32"),
        ("sub(50000, 40000)", "10000"),
        ("3000 + 3000", "6000"),
        ("Bool::select(Nat::le_bool(50000, 60000), 8, 16)", "8"),
        ("BitVec::to_nat(BitVec::add(width_8, width_8))", "144"),
        // Part of the width is unknown.
        ("8 * 100 + n", "800 + n"),
        ("5000 * 5000 + n", "Succ(24999999 + n)"),
        ("mod(255, 256) + unknown", "255 + unknown"),
        ("mod(255, 256) * 2 + unknown", "sub(511, 1) + unknown"),
    ].into_iter().enumerate() {
        let (from, to) = (from.replace("width_8", &format!("eight{i}")), to);
        check(&format!("fn eight{i}() -> BitVec(8) {{ BitVec::of_nat(200) }}
            fn cast{i}(n: Nat, x: BitVec({from})) -> BitVec({to}) {{ x }}
            fn back{i}(n: Nat, x: BitVec({to})) -> BitVec({from}) {{ x }}
            // Here the width is found by unification.
            fn hole{i}(n: Nat, x: BitVec({from}), y: BitVec({to})) -> Nat {{ width_of(first_of(x, y)) }}"))
            .unwrap_or_else(|e| panic!("{from} and {to}: {e}"));
    }
    for (i, (from, to)) in [
        ("mod(255, 256)", "254"),
        ("3000 + 3000", "6001"),
        ("pow(2, 80)", "0x1_0000_0000_0000_0000_0001"),
        ("8 * 100 + n", "801 + n"),
        ("mod(unknown, 256)", "unknown"),
    ].into_iter().enumerate() {
        let src = format!("fn bad{i}(n: Nat, x: BitVec({from})) -> BitVec({to}) {{ x }}");
        assert_eq!(check(&src), Err("type mismatch".into()), "{src}");
    }
}

/// The elaborator compares the arguments of two calls before unfolding them,
/// and never takes that comparison as more than a hint.
#[test]
fn calls_in_types() {
    let mut module = words();
    let mut check = |src: &str| {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty(), "{src}: {:?}", ast.errors);
        module.extend(&ast).map_err(|e| e.message)
    };
    check("fn pick(b: Bool, n: Nat) -> Nat { match b { true => 7, false => n } }
        fn spin(n: Nat) -> Nat { match n { 0 => 0, Succ(k) => spin(k) } }
        fn keep(a, b: Nat) -> Nat { a }
        fn wide(n: Nat) -> Nat { 5000 * n }").unwrap();
    for (i, (from, to)) in [
        ("5000 * n", "(4000 + 1000) * n"),
        ("5000 * n", "5000 * (0 + n)"),
        // Only one side needs unfolding, down to the call they share.
        ("wide(wide(n))", "(4999 + 1) * wide(0 + n)"),
        ("(4999 + 1) * wide(0 + n)", "wide(wide(n))"),
        // The arguments differ, but the definition ignores them.
        ("pick(true, n)", "pick(true, Succ(n))"),
        ("keep(n, spin(pow(2, 60)))", "keep(0 + n, spin(pow(2, 61)))"),
    ].into_iter().enumerate() {
        check(&format!("fn cast_call{i}(n: Nat, x: BitVec({from})) -> BitVec({to}) {{ x }}"))
            .unwrap_or_else(|e| panic!("{from} and {to}: {e}"));
    }
    for (i, (from, to)) in [
        ("pick(false, n)", "pick(false, Succ(n))"),
        ("pick(true, n)", "pick(false, n)"),
        ("keep(n, 1)", "keep(Succ(n), 1)"),
    ].into_iter().enumerate() {
        let src = format!("fn bad_call{i}(n: Nat, x: BitVec({from})) -> BitVec({to}) {{ x }}");
        assert_eq!(check(&src), Err("type mismatch".into()), "{src}");
    }
    // The first argument allows any `n`, so it must not settle on 3.
    check("fn later_five({ n: Nat }, h: BitVec(pick(true, n)), x: BitVec(n)) -> Nat { n }
        fn found_five(h: BitVec(pick(true, 3)), x: BitVec(5)) -> Nat { later_five(h, x) }").unwrap();
}

/// The same source gives the same proofs, down to the byte.
#[test]
fn output_is_repeatable() {
    let run = || wire::encode(&load("std/data/bitvec/core.hthr").1).unwrap();
    std::thread::Builder::new().stack_size(128 << 20).spawn(move || assert!(run() == run())).unwrap().join().unwrap();
}

/// The standard hash tables use a new random seed on every run. Ones with a
/// fixed hash are in `heather_k1::hash` and `heather_syntax_v2`.
#[test]
fn no_randomly_seeded_tables() {
    fn visit(dir: &Path, found: &mut Vec<String>) {
        for entry in fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() { visit(&path, found); continue }
            if path.extension().is_none_or(|x| x != "rs") || path.ends_with("src/hash.rs") { continue }
            let text = fs::read_to_string(&path).unwrap();
            for (i, line) in text.lines().enumerate() {
                let standard = line.contains("collections::") && (line.contains("HashMap") || line.contains("HashSet"));
                if standard || line.contains("RandomState") { found.push(format!("{}:{}", path.display(), i + 1)); }
            }
        }
    }
    let mut found = vec![];
    for name in ["k1", "k1-arena", "k1-omega", "k1-tactics", "k1-modules", "k1-store",
        "k1-cli", "k1-derive", "elab-v2-arena", "syntax-v2"] {
        visit(&Path::new(ROOT).join("../crates").join(name).join("src"), &mut found);
    }
    assert!(found.is_empty(), "use the tables with a fixed hash instead: {found:#?}");
}

/// A statement settles which operators it uses before its proof is compared
/// with it. Left open, the sums don't match as written, and unfolding them on
/// 64 bits runs out.
#[test]
fn operators_in_statements() {
    let mut module = words();
    module.extend(&parse_file("class Plus<A> { plus: A -> A -> A }
        designation + := Plus::plus;
        instance({ n: Nat }) Plus<BitVec(n)> { plus := BitVec::add }
        fn wide({ n: Nat }, x: BitVec(n)) -> BitVec(n) { BitVec::of_nat(BitVec::to_nat(x)) }
        axiom sum({ n: Nat }, a, b: BitVec(n)): wide(wide(a) + b) == a + b;
        theorem at_64(a, b: BitVec(64)): wide(wide(a) + b) == a + b { sum(a, b) }")).map_err(|e| e.message).unwrap();
}

/// Sums far past what single steps could reach, and claims that are off by one.
#[test]
fn large_numbers() {
    let mut module = words();
    module.extend(&parse_file("fn via(f: Nat -> Nat -> Nat, a, b: Nat) -> Nat { f(a, b) }
        fn one(f: Nat -> Nat, b: Nat) -> Nat { f(b) }
        fn one2(f: Nat -> Nat -> Nat, a: Nat) -> (Nat -> Nat) { f(a) }
        fn times(a, b: Nat) -> Nat { a * b }")).unwrap();
    let mut check = |claim: &str, i: usize| {
        let src = format!("fn word{i}(x: Nat) -> BitVec(64) {{ BitVec::of_nat(x) }} theorem claim{i}{claim} {{ Refl() }}")
            .replace("word(", &format!("word{i}("));
        let ast = parse_file(&src);
        assert!(ast.errors.is_empty(), "{src}: {:?}", ast.errors);
        module.extend(&ast).map_err(|e| e.message)
    };
    for (i, claim) in [
        "(): 18446744073709551616 * 3 == 55340232221128654848",
        "(): pow(2, 200) == 1606938044258990275541962092341162602522202993782792835301376",
        "(): 0x1_0000_0000_0000_0000 == pow(2, 64)",
        "(): div(pow(2, 200), pow(2, 64)) == pow(2, 136)",
        "(): mod(123456789012345678901234567890, 1000000007) == 197434842",
        "(): sub(pow(2, 101), pow(2, 100)) == pow(2, 100)",
        "(): sub(pow(2, 100), pow(2, 101)) == 0",
        "(): Nat::le_bool(pow(2, 101), pow(2, 100)) == false",
        "(): Nat::eq_bool(pow(2, 101), pow(2, 100) + pow(2, 100)) == true",
        // Dividing by 0 follows the definition.
        "(): div(pow(2, 64), 0) == 0",
        "(): mod(pow(2, 64), 0) == pow(2, 64)",
        // Unknowns, with many successors or in arguments that aren't needed.
        "(x: Nat): 18446744073709551616 + x == Succ(18446744073709551615 + x)",
        "(x: Nat): 5000000 + x == 2500000 + (2500000 + x)",
        "(x, y: Nat): Nat::le_bool(18446744073709551616 + x, 18446744073709551616 + y) == Nat::le_bool(x, y)",
        "(x: Nat): sub(pow(2, 70) + x, pow(2, 70)) == sub(x, 0)",
        "(x: Nat): 0 * div(x, 7) == 0",
        "(): pow(2, 64) * 0 == 0",
        // The operation arrives as a value, whole or with one argument.
        "(): via(times, pow(2, 64), pow(2, 64)) == pow(2, 128)",
        "(): via(div, pow(2, 200), pow(2, 64)) == pow(2, 136)",
        "(): via(div, pow(2, 64), 0) == 0",
        "(): one(times(pow(2, 64)), pow(2, 64)) == pow(2, 128)",
        "(): one(times(pow(2, 64)), 0) == 0",
        "(): one(one2(times, 4294967296), 4294967296) == pow(2, 64)",
        "(x: Nat): via(times, 2, x) == x + (x + 0)",
        "(x: Nat): 2 * x == x + (x + 0)",
        "(): BitVec::to_nat(BitVec::add(word(1234567890123456789), word(9999999999999999999))) == 11234567890123456788",
        "(): BitVec::add(word(18446744073709551615), word(1)) == word(0)",
        "(): BitVec::to_nat(BitVec::shift_left(word(1234567890123456789), 13)) == mod(1234567890123456789 * 8192, pow(2, 64))",
    ].into_iter().enumerate() {
        check(claim, i).unwrap_or_else(|e| panic!("{claim}: {e}"));
    }
    for (i, claim) in [
        "(): pow(2, 200) == 1606938044258990275541962092341162602522202993782792835301377",
        "(): pow(2, 64) == 0",
        "(): 18446744073709551616 * 3 == 55340232221128654849",
        "(): via(times, 18446744073709551616, 3) == 55340232221128654849",
        "(): one(times(18446744073709551616), 0) == 18446744073709551616",
        "(): via(div, pow(2, 64), 0) == 1",
        "(): mod(123456789012345678901234567890, 1000000007) == 197434843",
        "(): div(pow(2, 64), 0) == 1",
        "(): Nat::le_bool(pow(2, 101), pow(2, 100)) == true",
        "(x: Nat): 18446744073709551616 + x == 18446744073709551615 + x",
        "(x: Nat): 18446744073709551616 + x == 18446744073709551616",
        "(x, y: Nat): 5000000 + x == 5000000 + y",
        "(x: Nat): x * 0 == 0",
        "(): BitVec::add(word(18446744073709551615), word(1)) == word(1)",
    ].into_iter().enumerate() {
        assert_eq!(check(claim, 100 + i), Err("K1 rejected declaration".into()), "{claim}");
    }
}

/// Two large numbers that differ after a computation are refused at once, not
/// after taking a successor off both a few quintillion times.
#[test]
fn large_differences_are_quick() {
    let mut module = words();
    for claim in ["538083538014445555661 + 0 == 538083538014445555662", "pow(2, 90) + 1 == pow(2, 90) + 2"] {
        let start = std::time::Instant::now();
        let e = module.extend(&parse_file(&format!("theorem t: {claim} {{ Refl() }}"))).unwrap_err();
        assert_eq!(e.message, "K1 rejected declaration", "{claim}");
        assert!(start.elapsed().as_secs() < 60, "{claim} took {:?}", start.elapsed());
    }
}

/// Literals of at least 2^64 mean the same to both kernels.
#[test]
fn large_literals_agree() {
    let nat = Nat.expr();
    let refl = |a: &Expr| Refl(nat.clone(), a.clone()).expr();
    let id = |a: &Expr, b: &Expr| Id(nat.clone(), a.clone(), b.clone()).expr();
    let big = |n: &[u64]| NatBig(n.to_vec()).expr();
    let mut both = Pair { small: heather_k1::Env::default(), fast: Arena::new(true) };
    let two64 = big(&[0, 1]);
    for (ok, a, b) in [
        (true, two64.clone(), two64.clone()),
        (true, two64.clone(), Succ(NatLit(u64::MAX).expr()).expr()),
        (true, Succ(two64.clone()).expr(), big(&[1, 1])),
        (true, big(&[0, 0, 1]), Succ(big(&[u64::MAX, u64::MAX])).expr()),
        (false, two64.clone(), big(&[1, 1])),
        (false, two64.clone(), NatLit(0).expr()),
        (false, two64.clone(), Zero.expr()),
        (false, big(&[0, 1]), big(&[0, 0, 1])),
        // Only the shortest form is a number.
        (false, big(&[5]), NatLit(5).expr()),
        (false, big(&[0, 1, 0]), two64.clone()),
        (false, big(&[]), Zero.expr()),
    ] {
        assert_eq!(both.add(0, &id(&a, &b), &refl(&a)).is_some(), ok, "{a:?} {b:?}");
    }
}

/// How to call one of the library's word operations.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Shape { OfNat, ToNat, Get, Zip, One, Scan }
/// Each operation, with the definitions it's built from.
const WORD_OPS: [(Shape, &[&str]); 11] = [
    (Shape::OfNat, &["advance_digit", "digit", "of_nat"]),
    (Shape::ToNat, &["Nat::of_bit", "to_nat"]),
    (Shape::Get, &["get_or_zero"]),
    (Shape::Get, &["get_or_zero", "bit_at"]),
    (Shape::Zip, &["head_bit", "tail_bits", "zip_with"]),
    (Shape::One, &["Bool::not", "complement"]),
    (Shape::One, &["get_or_zero", "bit_at", "shift_left_one"]),
    (Shape::One, &["get_or_zero", "bit_at", "shift_right_one"]),
    (Shape::One, &["get_or_zero", "bit_at", "arithmetic_shift_right_one"]),
    (Shape::Scan, &["sum_bit", "carry_majority", "add_bits"]),
    (Shape::Scan, &["sum_bit", "borrow_next", "sub_bits"]),
];
struct Names { cons: u32, bit: u32, of_nat: u32, gates: Vec<u32> }
impl Names {
    fn new(m: &Module) -> Self {
        let id = |n: &str| m.lookup(n).unwrap_or_else(|| panic!("no `{n}`"));
        Names { cons: id("BitVec") + 2, bit: id("Bool"), of_nat: id("BitVec::of_nat"),
            gates: ["Bool::or", "Bool::and", "Bool::xor"].map(id).to_vec() }
    }
    fn bit(&self, b: bool) -> Expr { Const(self.bit + 1 + u32::from(b), vec![]).expr() }
    /// A word written out bit by bit, or as a number if that nests too deeply.
    fn word(&self, bits: &[bool]) -> Expr {
        if bits.len() > 129 {
            let mut n: Vec<u64> = bits.chunks(64).map(|c| c.iter().rev().fold(0, |n, &b| n << 1 | u64::from(b))).collect();
            while n.last() == Some(&0) { n.pop(); }
            let n = match n[..] { [] => NatLit(0), [n] => NatLit(n), _ => NatBig(n) };
            return Const(self.of_nat, vec![]).expr().apps([NatLit(bits.len() as u64).expr(), n.expr()]);
        }
        let nil = Const(self.cons - 1, vec![]).expr();
        bits.iter().rev().enumerate().fold(nil, |tail, (k, &b)| Const(self.cons, vec![]).expr()
            .apps([NatLit(k as u64).expr(), self.bit(b), tail]))
    }
    /// Every call on words of `width` bits.
    fn calls(&self, f: u32, shape: Shape, width: u64) -> Vec<Expr> {
        let n = || NatLit(width).expr();
        let words: Vec<_> = (0..1u64 << width).map(|x| self.word(&(0..width).map(|i| x >> i & 1 == 1).collect::<Vec<_>>())).collect();
        let call = |xs: Vec<Expr>| Const(f, vec![]).expr().apps(xs);
        let mut out = vec![];
        if shape == Shape::OfNat { return (0..10).map(|x| call(vec![n(), NatLit(x).expr()])).collect(); }
        for a in &words {
            match shape {
                Shape::ToNat | Shape::One => out.push(call(vec![n(), a.clone()])),
                Shape::Get => out.extend((0..5).map(|i| call(vec![n(), a.clone(), NatLit(i).expr()]))),
                _ => for b in &words {
                    match shape {
                        Shape::Zip => out.extend(self.gates.iter().map(|&g| call(vec![n(), Const(g, vec![]).expr(), a.clone(), b.clone()]))),
                        _ => out.extend([false, true].map(|c| call(vec![n(), a.clone(), b.clone(), self.bit(c)]))),
                    }
                },
            }
        }
        out
    }
}
impl Pair {
    /// The same call, by way of a variable that holds the function on its
    /// first `k` arguments. All of it must be closed.
    fn passed(&self, e: &Expr, k: usize) -> Expr {
        let (f, xs) = e.spine();
        let known = f.clone().apps(xs[..k].iter().cloned());
        let rest = Var(0).expr().apps(xs[k..].iter().cloned());
        let ty = self.small.infer(0, &known, 1 << 24).unwrap();
        App(Lam(ty, rest).expr(), known).expr()
    }
    /// Both kernels' answer, once they agree. The fast one must also give it
    /// when the function is passed around, with any number of its arguments.
    fn agree_on(&mut self, e: &Expr) -> String {
        let small = answer(e, &mut |e| self.small.whnf(0, e, 1 << 24).unwrap());
        for e in std::iter::once(e.clone()).chain((0..e.spine().1.len()).map(|k| self.passed(e, k)).collect::<Vec<_>>()) {
            let fast = answer(&e, &mut |e| {
                let e = self.fast.import(e).unwrap();
                self.fast.whnf(0, e, 1 << 24).unwrap()
            });
            assert_eq!(small, fast, "{e:?}");
        }
        small
    }
}
fn both_kernels() -> (Module, Pair) {
    let (module, decls) = load("std/data/bitvec/core.hthr");
    (module, kernels(&decls))
}
fn big_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new().stack_size(128 << 20).spawn(f).unwrap().join().unwrap();
}

/// Every word operation gives what its definition gives, on every short word.
#[test]
fn word_operations_agree() {
    big_stack(|| {
        let (module, mut both) = both_kernels();
        let names = Names::new(&module);
        for (shape, group) in WORD_OPS {
            let name = format!("BitVec::{}", group.last().unwrap());
            let id = module.lookup(&name).unwrap();
            assert!(both.fast.word_shortcut(id), "`{name}` is slow");
            for width in 0..4 {
                for e in names.calls(id, shape, width) { both.agree_on(&e); }
            }
        }
    });
}

/// Swap one of the constants in `e` for the other of its pair.
fn swap(e: &Expr, (a, b): (u32, u32), rng: &mut Rng) -> Option<Expr> {
    fn walk(e: &Expr, pair: (u32, u32), left: &mut usize) -> Expr {
        if let Const(c, ls) = &**e && (*c == pair.0 || *c == pair.1) {
            *left = left.wrapping_sub(1);
            return if *left == 0 { Const(pair.0 + pair.1 - c, ls.clone()).expr() } else { e.clone() };
        }
        e.map(left, |left, x, _| Ok(walk(x, pair, left)), |_, l| Ok(l.clone())).unwrap().expr()
    }
    let mut left = 0;
    walk(e, (a, b), &mut left);
    let count = 0usize.wrapping_sub(left);
    (count > 0).then(|| walk(e, (a, b), &mut (rng.below(count) + 1)))
}
/// Break the definitions of word operations. One that still fits the
/// equations, for another gate or carry, stays fast. Either way it must give
/// what the broken definition gives.
fn damaged_words(seed: u64, wanted: usize) {
    let (module, mut both) = both_kernels();
    let names = Names::new(&module);
    let mut rng = Rng(seed);
    let (mut same, mut changed, mut lost, mut refused) = (0, 0, 0, 0);
    // What the unbroken definitions give.
    let right: Vec<Vec<_>> = WORD_OPS.iter().map(|&(shape, group)| {
        let id = module.lookup(&format!("BitVec::{}", group.last().unwrap())).unwrap();
        (0..3).flat_map(|width| names.calls(id, shape, width)).map(|e| both.agree_on(&e)).collect()
    }).collect();
    for round in 0..wanted {
        let (shape, group) = WORD_OPS[round % WORD_OPS.len()];
        // Mostly break the operation itself.
        let victim = if rng.below(2) == 0 { group.len() - 1 } else { rng.below(group.len()) };
        let mut ids = HashMap::new();
        let ok = group.iter().enumerate().all(|(i, name)| {
            let id = module.lookup(&format!("BitVec::{name}")).or_else(|| module.lookup(name)).unwrap_or_else(|| panic!("no `{name}`"));
            let entry = both.small.decl(id).unwrap();
            let heather_k1::Kind::Def(body) = &entry.kind else { panic!("`{name}` isn't a definition") };
            let (params, ty, mut body) = (entry.univ_params, relink(&entry.ty, &ids), relink(body, &ids));
            if i == victim {
                // Most random damage doesn't type-check here. Swapping bits does.
                let swapped = (rng.below(4) != 0).then(|| swap(&body, (names.bit + 1, names.bit + 2), &mut rng)).flatten();
                body = swapped.unwrap_or_else(|| {
                    let spare = pick(body.clone(), &mut rng);
                    damage(&body, &spare, &mut rng)
                });
            }
            both.add(params, &ty, &body).map(|new| ids.insert(id, new)).is_some()
        });
        if !ok { refused += 1; continue }
        let last = both.small.len() as u32 - 1;
        let now: Vec<_> = (0..3).flat_map(|width| names.calls(last, shape, width)).map(|e| both.agree_on(&e)).collect();
        match both.fast.word_shortcut(last) {
            false => lost += 1,
            true if now == right[round % WORD_OPS.len()] => same += 1,
            true => changed += 1,
        }
    }
    eprintln!("fast and right {same}, fast and different {changed}, no longer fast {lost}, refused {refused}");
    assert!(same * 20 > wanted && changed * 20 > wanted && lost > 4);
}
#[test]
fn word_shortcuts_survive_damage() { big_stack(|| damaged_words(0x5eed_0007, 1500)); }

/// Long random words against arithmetic done here, bit by bit.
#[test]
fn long_words() {
    big_stack(|| {
        let (module, decls) = load("std/data/bitvec/core.hthr");
        let names = Names::new(&module);
        let mut db = fast_kernel(&decls);
        let mut rng = Rng(0x5eed_0008);
        let id = |n: &str| Const(module.lookup(&format!("BitVec::{n}")).unwrap(), vec![]).expr();
        for width in [1usize, 2, 7, 63, 64, 65, 127, 128, 129, 512] {
            for round in 0..6 {
                let n = NatLit(width as u64).expr();
                // Include all zeros and all ones, where carries go furthest.
                let mut random = |kind: usize| -> Vec<bool> { (0..width).map(|_| match kind { 0 => false, 1 => true, _ => rng.below(2) == 0 }).collect() };
                let (a, b) = (random(round), random((round + 1) % 6));
                let (x, y) = (names.word(&a), names.word(&b));
                let by = round * width / 5;
                let count = NatLit(by as u64).expr();
                let sum = |b: &[bool], mut c: bool| -> Vec<bool> {
                    a.iter().zip(b).map(|(&a, &b)| { let n = u8::from(a) + u8::from(b) + u8::from(c); c = n > 1; n & 1 == 1 }).collect()
                };
                let not_b: Vec<_> = b.iter().map(|b| !b).collect();
                let zip = |f: fn(bool, bool) -> bool| -> Vec<bool> { a.iter().zip(&b).map(|(&a, &b)| f(a, b)).collect() };
                let at = |i: usize, past: bool| a.get(i).copied().unwrap_or(past);
                let two = || vec![n.clone(), x.clone(), y.clone()];
                let shift = || vec![n.clone(), x.clone(), count.clone()];
                for (name, args, want) in [
                    ("add", two(), sum(&b, false)),
                    ("sub", two(), sum(&not_b, true)),
                    ("bxor", two(), zip(|a, b| a ^ b)),
                    ("band", two(), zip(|a, b| a & b)),
                    ("bor", two(), zip(|a, b| a | b)),
                    ("complement", vec![n.clone(), x.clone()], a.iter().map(|a| !a).collect()),
                    ("shift_left", shift(), (0..width).map(|i| i >= by && at(i - by, false)).collect()),
                    ("shift_right", shift(), (0..width).map(|i| at(i + by, false)).collect()),
                    ("arithmetic_shift_right", shift(), (0..width).map(|i| at(i + by, a[width - 1])).collect()),
                ] {
                    let e = id(name).apps(args);
                    let mut whnf = |e: &Expr| { let e = db.import(e).unwrap(); db.whnf(0, e, 1 << 24).unwrap() };
                    assert_eq!(answer(&e, &mut whnf), answer(&names.word(&want), &mut whnf), "{name} {a:?} {b:?}");
                    // Through a number and back.
                    let e = Const(names.of_nat, vec![]).expr().apps([n.clone(), id("to_nat").apps([n.clone(), e])]);
                    assert_eq!(answer(&e, &mut whnf), answer(&names.word(&want), &mut whnf), "{name} as a number");
                }
            }
        }
    });
}

/// Word types and operations that look right and aren't.
#[test]
fn near_misses_get_no_word_shortcut() {
    let (mut module, mut decls) = load("std/data/bitvec/core.hthr");
    let mut fast = |src: &str| {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty(), "{src}: {:?}", ast.errors);
        extend(&mut module, &ast, &mut decls).unwrap_or_else(|e| panic!("{src}: {e}"));
        let db = fast_kernel(&decls);
        db.word_shortcut(module.len() as u32 - 1)
    };
    let map = |name: &str, ty: &str, bit: &str| format!("fn {name}({{ n: Nat }}, w: {ty}(n)) -> {ty}(n) {{ match w {{
        No{ty} => No{ty}, Add{ty}(k, b, _) with (ih) => Add{ty}(k, {bit}, ih) }} }}");
    for (fits, src) in [
        // Another library's words work too, whatever their bits are called.
        (true, format!("inductive Coin {{ heads, tails }}
            inductive Coins: Nat → Sort {{ NoCoins: Coins(0), AddCoins(n: Nat, b: Coin, rest: Coins(n)): Coins(Succ(n)) }}
            {}", map("turn", "Coins", "match b { Coin::heads => Coin::tails, Coin::tails => Coin::heads }"))),
        (false, format!("inductive Trit {{ low, mid, high }}
            inductive Trits: Nat → Sort {{ NoTrits: Trits(0), AddTrits(n: Nat, b: Trit, rest: Trits(n)): Trits(Succ(n)) }}
            {}", map("same_trits", "Trits", "b"))),
        (false, format!("inductive Skips: Nat → Sort {{ NoSkips: Skips(0), AddSkips(n: Nat, b: Bool, rest: Skips(n)): Skips(Succ(Succ(n))) }}
            {}", map("same_skips", "Skips", "b"))),
        (false, format!("inductive Later: Nat → Sort {{ NoLater: Later(1), AddLater(n: Nat, b: Bool, rest: Later(n)): Later(Succ(n)) }}
            {}", map("same_later", "Later", "b"))),
        // The rest is always empty, or of a length that isn't one less.
        (false, format!("inductive Ones: Nat → Sort {{ NoOnes: Ones(0), AddOnes(n: Nat, b: Bool, rest: Ones(0)): Ones(Succ(n)) }}
            {}", map("same_ones", "Ones", "b"))),
        (false, "inductive Halves: Nat → Sort { NoHalves: Halves(0), AddHalves(n: Nat, b: Bool, rest: Halves(half(n))): Halves(Succ(n)) }
            fn same_halves({ n: Nat }, w: Halves(n)) -> Halves(n) { match w {
                NoHalves => NoHalves, AddHalves(k, b, _) with (ih) => AddHalves(k, b, ih) } }".replace("half(n)", "BitVec::high_bits(n)")),
        // A second word of another length, a carry that is a number, and a longer result.
        (false, "fn add_from_empty({ n: Nat }, a: BitVec(n), b: BitVec(0), c: Bool) -> BitVec(n) { a }".into()),
        (false, "fn add_to_pair({ n: Nat }, a, b: BitVec(n), c: Nat) -> BitVec(n) { a }".into()),
        (false, "fn add_all({ n: Nat }, a, b: BitVec(n), c: Bool) -> BitVec(Succ(n)) { BCons(n, c, a) }".into()),
        (true, "fn invert({ n: Nat }, x: BitVec(n)) -> BitVec(n) { match x {
            BNil => BNil, BCons(k, b, _) with (ih) => BCons(k, Bool::not(b), ih) } }".into()),
        // Wrong only at one place in a long word.
        (false, "fn invert_most({ n: Nat }, x: BitVec(n)) -> BitVec(n) { match x {
            BNil => BNil, BCons(k, b, _) with (ih) => BCons(k, Bool::select(Nat::eq_bool(k, 1000), b, Bool::not(b)), ih) } }".into()),
        (false, "fn low_only({ n: Nat }, x: BitVec(n)) -> BitVec(n) { match x {
            BNil => BNil, BCons(k, b, t) => BCons(k, Bool::not(b), t) } }".into()),
        (false, "fn value_up_to({ n: Nat }, x: BitVec(n)) -> Nat { match x {
            BNil => 0, BCons(k, b, _) with (ih) => Bool::select(Nat::eq_bool(k, 1000), 0, (ih + ih) + Nat::of_bit(b)) } }".into()),
        (true, "fn up_with_one({ n: Nat }, x: BitVec(n)) -> BitVec(n) { BitVec::tabulate(n, λ i => match i { 0 => true, Succ(k) => BitVec::bit_at(x, k) }) }".into()),
        // Each fits all but the last equation for its shift.
        (false, "fn up_in_place({ n: Nat }, x: BitVec(n)) -> BitVec(n) { BitVec::tabulate(n, λ i => match i { 0 => false, Succ(k) => BitVec::bit_at(x, Succ(k)) }) }".into()),
        (false, "fn up_twice({ n: Nat }, x: BitVec(n)) -> BitVec(n) { BitVec::shift_left_one(BitVec::shift_left_one(x)) }".into()),
        (false, "fn up_until({ n: Nat }, x: BitVec(n)) -> BitVec(n) { BitVec::tabulate(n, λ i => match i { 0 => false, Succ(k) => Bool::select(Nat::eq_bool(k, 1000), true, BitVec::bit_at(x, k)) }) }".into()),
        (false, "fn down_twice({ n: Nat }, x: BitVec(n)) -> BitVec(n) { BitVec::shift_right_one(BitVec::shift_right_one(x)) }".into()),
        // Highest bit first.
        (false, "fn value_reversed({ n: Nat }, x: BitVec(n)) -> Nat { match x {
            BNil => 0, BCons(k, b, _) with (ih) => ih + Nat::of_bit(b) * (2 ^ k) } }".into()),
        (false, "fn value_from_one({ n: Nat }, x: BitVec(n)) -> Nat { match x {
            BNil => 1, BCons(k, b, _) with (ih) => (ih + ih) + Nat::of_bit(b) } }".into()),
        (false, "fn bit_until({ n: Nat }, x: BitVec(n), i: Nat) -> Bool { match x {
            BNil => false, BCons(_, b, t) => match i { 0 => b, Succ(j) => Bool::select(Nat::eq_bool(j, 1000), false, BitVec::bit_at(t, j)) } } }".into()),
        (false, "fn bit_flipped({ n: Nat }, x: BitVec(n), i: Nat) -> Bool { match x generalizing (i) {
            BNil => false, BCons(_, b, _) with (ih) => match i { 0 => Bool::not(b), Succ(j) => ih(j) } } }".into()),
        (false, "fn gate_one_side({ n: Nat }, f: Bool → Bool → Bool, x, y: BitVec(n)) -> BitVec(n) { BitVec::zip_with(λ a b => f(a, a), x, y) }".into()),
        (false, "fn gate_backwards({ n: Nat }, f: Bool → Bool → Bool, x, y: BitVec(n)) -> BitVec(n) { BitVec::zip_with(f, y, x) }".into()),
        (false, "fn of_nat_reversed({ n: Nat }, x: Nat) -> BitVec(n) { match n {
            0 => BNil, Succ(k) with (ih) => BCons(k, BitVec::odd_bit(BitVec::high_bits(x)), ih) } }".into()),
        (false, "fn add_no_carry({ n: Nat }, a, b: BitVec(n), c: Bool) -> BitVec(n) { match a generalizing (b, c) {
            BNil => BNil, BCons(k, d, _) with (ih) => BCons(k, Bool::xor(d, BitVec::head_bit(b)), ih(BitVec::tail_bits(b), BitVec::get_or_zero(BitVec::tail_bits(b), 0))) } }".into()),
        // Without an axiom, an empty word can only be `BNil`. With one, each of
        // these is an operation except that it ends in a word nobody knows.
        (false, "axiom end: BitVec(0);
            fn of_nat_end({ n: Nat }, x: Nat) -> BitVec(n) { match n generalizing (x) {
                0 => end, Succ(k) with (ih) => BCons(k, BitVec::odd_bit(x), ih(BitVec::high_bits(x))) } }".into()),
        (false, "fn invert_end({ n: Nat }, x: BitVec(n)) -> BitVec(n) { match x {
            BNil => end, BCons(k, b, _) with (ih) => BCons(k, Bool::not(b), ih) } }".into()),
        (false, "fn zip_end({ n: Nat }, f: Bool → Bool → Bool, x, y: BitVec(n)) -> BitVec(n) { match x generalizing (y) {
            BNil => end, BCons(k, b, _) with (ih) => BCons(k, f(b, BitVec::head_bit(y)), ih(BitVec::tail_bits(y))) } }".into()),
        (false, "fn add_end({ n: Nat }, a, b: BitVec(n), c: Bool) -> BitVec(n) { match a generalizing (b, c) {
            BNil => end, BCons(k, d, _) with (ih) => BCons(k, BitVec::sum_bit(d, BitVec::head_bit(b), c),
                ih(BitVec::tail_bits(b), BitVec::carry_majority(d, BitVec::head_bit(b), c))) } }".into()),
        (false, "fn list_end(n: Nat, f: Nat → Bool) -> BitVec(n) { match n generalizing (f) {
                0 => end, Succ(k) with (ih) => BCons(k, f(0), ih(λ (i: Nat) => f(Succ(i)))) } }
            fn up_end({ n: Nat }, x: BitVec(n)) -> BitVec(n) { list_end(n, λ i => match i { 0 => false, Succ(k) => BitVec::bit_at(x, k) }) }".into()),
        (false, "fn down_end({ n: Nat }, x: BitVec(n)) -> BitVec(n) { list_end(n, λ i => BitVec::bit_at(x, Succ(i))) }".into()),
        // Here only the empty word is unknown.
        (false, "fn up_empty({ n: Nat }, x: BitVec(n)) -> BitVec(n) { match n generalizing (x) {
            0 => end, Succ(k) => BCons(k, false, BitVec::tabulate(k, λ i => BitVec::bit_at(x, i))) } }".into()),
        (false, "fn down_empty({ n: Nat }, x: BitVec(n)) -> BitVec(n) { match n generalizing (x) {
            0 => end, Succ(k) => BCons(k, BitVec::bit_at(x, 1), BitVec::tabulate(k, λ i => BitVec::bit_at(x, Succ(Succ(i))))) } }".into()),
        (true, "fn up_right({ n: Nat }, x: BitVec(n)) -> BitVec(n) { match n generalizing (x) {
            0 => BNil, Succ(k) => BCons(k, false, BitVec::tabulate(k, λ i => BitVec::bit_at(x, i))) } }".into()),
        (true, "fn down_right({ n: Nat }, x: BitVec(n)) -> BitVec(n) { match n generalizing (x) {
            0 => BNil, Succ(k) => BCons(k, BitVec::bit_at(x, 1), BitVec::tabulate(k, λ i => BitVec::bit_at(x, Succ(Succ(i))))) } }".into()),
        // And here only the end of the others.
        (false, "fn up_late({ n: Nat }, x: BitVec(n)) -> BitVec(n) { match n generalizing (x) {
            0 => BNil, Succ(k) => BCons(k, false, list_end(k, λ i => BitVec::bit_at(x, i))) } }".into()),
        (false, "fn down_late({ n: Nat }, x: BitVec(n)) -> BitVec(n) { match n generalizing (x) {
            0 => BNil, Succ(k) => BCons(k, BitVec::bit_at(x, 1), list_end(k, λ i => BitVec::bit_at(x, Succ(Succ(i))))) } }".into()),
        // Direct-match, CPS, and split-form HalfStep OfNat, plus linear ToNat variants and near-misses.
        (true, "fn of_nat_direct({ n: Nat }, x: Nat) -> BitVec(n) { match n generalizing (x) {
            0 => BNil, Succ(k) with (ih) => match BitVec::digit(x) {
                BitVec::HalfStep::Even(q) => BCons(k, false, ih(q)),
                BitVec::HalfStep::Odd(q) => BCons(k, true, ih(q)),
            } } }".into()),
        (true, "fn of_nat_cps({ n: Nat }, x: Nat) -> BitVec(n) { match n generalizing (x) {
            0 => BNil, Succ(k) with (ih) => (match BitVec::digit(x) {
                BitVec::HalfStep::Even(q) => λ (f: Bool -> Nat -> BitVec(Succ(k))) => f(false, q),
                BitVec::HalfStep::Odd(q) => λ (f: Bool -> Nat -> BitVec(Succ(k))) => f(true, q),
            })(λ b q => BCons(k, b, ih(q))) } }".into()),
        (true, "fn of_nat_split({ n: Nat }, x: Nat) -> BitVec(n) { match n generalizing (x) {
            0 => BNil, Succ(k) with (ih) => BCons(k, BitVec::odd_bit(x), ih(BitVec::high_bits(x))) } }".into()),
        (false, "fn of_nat_swapped_bits({ n: Nat }, x: Nat) -> BitVec(n) { match n generalizing (x) {
            0 => BNil, Succ(k) with (ih) => match BitVec::digit(x) {
                BitVec::HalfStep::Even(q) => BCons(k, true, ih(q)),
                BitVec::HalfStep::Odd(q) => BCons(k, false, ih(q)),
            } } }".into()),
        (false, "fn of_nat_cps_swapped({ n: Nat }, x: Nat) -> BitVec(n) { match n generalizing (x) {
            0 => BNil, Succ(k) with (ih) => (match BitVec::digit(x) {
                BitVec::HalfStep::Even(q) => λ (f: Bool -> Nat -> BitVec(Succ(k))) => f(true, q),
                BitVec::HalfStep::Odd(q) => λ (f: Bool -> Nat -> BitVec(Succ(k))) => f(false, q),
            })(λ b q => BCons(k, b, ih(q))) } }".into()),
        (false, "fn of_nat_wrong_quot({ n: Nat }, x: Nat) -> BitVec(n) { match n generalizing (x) {
            0 => BNil, Succ(k) with (ih) => match BitVec::digit(x) {
                BitVec::HalfStep::Even(q) => BCons(k, false, ih(Succ(q))),
                BitVec::HalfStep::Odd(q) => BCons(k, true, ih(q)),
            } } }".into()),
        (true, "fn to_nat_mul_r({ n: Nat }, x: BitVec(n)) -> Nat { match x {
            BNil => 0, BCons(_, b, _) with (ih) => Nat::of_bit(b) + ih * 2 } }".into()),
        (true, "fn to_nat_mul_l({ n: Nat }, x: BitVec(n)) -> Nat { match x {
            BNil => 0, BCons(_, b, _) with (ih) => 2 * ih + Nat::of_bit(b) } }".into()),
        (true, "fn to_nat_add_self({ n: Nat }, x: BitVec(n)) -> Nat { match x {
            BNil => 0, BCons(_, b, _) with (ih) => (ih + ih) + Nat::of_bit(b) } }".into()),
        (false, "fn to_nat_times_three({ n: Nat }, x: BitVec(n)) -> Nat { match x {
            BNil => 0, BCons(_, b, _) with (ih) => Nat::of_bit(b) + ih * 3 } }".into()),
        (false, "fn to_nat_flipped_bit({ n: Nat }, x: BitVec(n)) -> Nat { match x {
            BNil => 0, BCons(_, b, _) with (ih) => Nat::of_bit(Bool::not(b)) + ih * 2 } }".into()),
    ] {
        assert_eq!(fast(&src), fits, "{src}");
    }
}

/// The small (unaccelerated) kernel checks `BitVec::to_nat(BitVec::of_nat(x)) == x`
/// on 64-bit words in linear time in `x` (without exponential blowup in width or value).
#[test]
fn small_kernel_word_nat_is_linear() {
    big_stack(|| {
        let (mut module, mut decls) = load("std/data/bitvec/core.hthr");
        let src = "
            theorem n1_u64(): BitVec::to_nat(BitVec::of_nat(1, n := 64)) == 1 { Refl() }
            theorem n8_u64(): BitVec::to_nat(BitVec::of_nat(8, n := 64)) == 8 { Refl() }
            theorem n100_u64(): BitVec::to_nat(BitVec::of_nat(100, n := 64)) == 100 { Refl() }
            theorem n512_u64(): BitVec::to_nat(BitVec::of_nat(512, n := 64)) == 512 { Refl() }
        ";
        let ast = parse_file(src);
        assert!(ast.errors.is_empty(), "{:?}", ast.errors);
        extend(&mut module, &ast, &mut decls).unwrap_or_else(|e| panic!("{e}"));
        let n_base = decls.len() - 4;
        let small = wire::replay(&statements(&decls[..n_base]), LIMITS).unwrap();
        // Measured: 1 -> ~66k, 8 -> ~94k, 100 -> ~459k, 512 -> ~2.11M steps (was > 2^64).
        for (label, max_steps, decl) in [
            ("1", 100_000u64, &decls[n_base]),
            ("8", 150_000, &decls[n_base + 1]),
            ("100", 600_000, &decls[n_base + 2]),
            ("512", 2_500_000, &decls[n_base + 3]),
        ] {
            let Decl::Def { univ_params, ty, body, .. } = decl else { panic!("expected def") };
            let claim = App(Lam(ty.clone(), Zero.expr()).expr(), body.clone()).expr();
            small.infer(*univ_params, &claim, max_steps)
                .unwrap_or_else(|e| panic!("small kernel failed for {label} within {max_steps} steps: {e:?}"));
        }
    });
}

/// Runs of machine code far past what single steps could reach.
#[test]
fn word_claims() {
    let mut module = words();
    let mut check = |src: &str| {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty(), "{src}: {:?}", ast.errors);
        module.extend(&ast).map_err(|e| e.message)
    };
    check("fn spin(n: Nat) -> Nat { match n { 0 => 0, Succ(k) with (ih) => ih } }
        fn w(x: Nat) -> BitVec(64) { BitVec::of_nat(x) }
        fn mix(x: BitVec(64)) -> BitVec(64) { BitVec::add(BitVec::bxor(x, BitVec::shift_left(x, 13)), w(0x9e3779b97f4a7c15)) }
        fn run(k: Nat, x: BitVec(64)) -> BitVec(64) { match k generalizing (x) { 0 => x, Succ(_) with (ih) => ih(mix(x)) } }
        fn is_empty({ n: Nat }, x: BitVec(n)) -> Bool { match x { BNil => true, BCons(_, _, _) => false } }").unwrap();
    let mix = |x: u64| (x ^ x << 13).wrapping_add(0x9e37_79b9_7f4a_7c15);
    let end = (0..1000).fold(1, |x, _| mix(x));
    let right = [
        format!("(): run(1000, w(1)) == w({end})"),
        format!("(): BitVec::to_nat(run(1000, w(1))) == {end}"),
        // Unknown bits and words. The rest still works by definition.
        "(b: Bool): BitVec::bxor(BCons(1, b, BCons(0, true, BNil)), BCons(1, false, BCons(0, true, BNil)))
            == BCons(1, Bool::xor(b, false), BCons(0, false, BNil))".into(),
        "(b: Bool): BitVec::tail_bits(BCons(8, b, BitVec::of_nat(200))) == BitVec::of_nat(200)".into(),
        "(x: BitVec(64)): BitVec::to_nat(BitVec::add(x, w(1))) == BitVec::to_nat(BitVec::add_bits(x, w(1), false))".into(),
        "(x: BitVec(8)): BitVec::zip_with(λ a b => b, BCons(8, true, x), BitVec::of_nat(3)) == BCons(8, true, BitVec::zip_with(λ a b => b, x, BitVec::of_nat(1)))".into(),
        // A gate with an unknown inside, where it isn't used and where it is.
        "(u: Bool): BitVec::zip_with(λ a b => match a { true => u, false => b }, w(0), w(5)) == w(5)".into(),
        "(u: Bool): BitVec::head_bit(BitVec::zip_with(λ a b => match a { true => u, false => b }, w(1), w(5))) == u".into(),
        // Arguments that are ignored and would never finish.
        "(): BitVec::of_nat(spin(pow(2, 60)), n := 0) == BNil".into(),
        "(): BitVec::to_nat(BitVec::add(BitVec::of_nat(pow(2, 4095)), BitVec::of_nat(pow(2, 4095) + 5, n := 4096))) == 5".into(),
        "(): is_empty(BitVec::add(BNil, BNil)) == true".into(),
        "(): BitVec::get_or_zero(BNil, spin(pow(2, 60))) == false".into(),
        "(): is_empty(w(77)) == false".into(),
        "(): BitVec::to_nat(BNil) == 0".into(),
        "(): BitVec::zip_with(λ a b => match a { true => Nat::eq_bool(spin(pow(2, 60)), 0), false => b }, w(0), w(5)) == w(5)".into(),
    ];
    for (i, claim) in right.iter().enumerate() {
        check(&format!("theorem right{i}{claim} {{ Refl() }}")).unwrap_or_else(|e| panic!("{claim}: {e}"));
    }
    let wrong = [
        format!("(): run(1000, w(1)) == w({})", end ^ 1 << 40),
        format!("(): run(999, w(1)) == w({end})"),
        "(): w(18446744073709551615) == w(0)".into(),
        "(u: Bool): BitVec::zip_with(λ a b => match a { true => u, false => b }, w(1), w(5)) == w(5)".into(),
        "(b: Bool): BCons(8, b, BitVec::of_nat(200)) == BitVec::of_nat(400)".into(),
        // True, but only by proof.
        "(x: BitVec(1)): BCons(0, BitVec::head_bit(x), BNil) == x".into(),
        "(x: BitVec(64)): BitVec::bxor(x, w(0)) == x".into(),
    ];
    for (i, claim) in wrong.iter().enumerate() {
        assert!(check(&format!("theorem wrong{i}{claim} {{ Refl() }}")).is_err(), "{claim}");
    }
}
