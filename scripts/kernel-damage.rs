//! What a copy of the small kernel, or with the feature `fast` of the fast one, says about damaged declarations of the library. `scripts/kernel-damage` builds
//! this twice, with two versions of the kernel, and compares. The same numbers make the same damage in both.
//!
//!     damage FILE FUEL FROM COUNT OUT        numbers FROM to FROM + COUNT
//!     damage FILE FUEL ONLY OUT              the numbers in the file ONLY
//!     damage FILE FUEL ONLY OUT.k1           writes them, after all of FILE, and checks nothing
use heather_k1::{*, Node::*};
use std::{collections::BTreeMap, fs, sync::{Mutex, atomic::{AtomicUsize, Ordering::Relaxed}}, thread};
type L = LevelExpr;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 11) % n.max(1) as u64) as usize
    }
}

/// Where to change a term. Random places rarely hit most of these.
const PLACES: [&str; 9] = ["anywhere", "a universe", "a variable under binders", "the type of a λ", "the motive of a recursor",
    "a part of an equation", "a proof or type in bars", "a part of a pair", "an argument"];
/// Shared terms are met once for each use, and a term can have billions of uses.
const LOOK: usize = 20_000;

struct Walk<'a> { env: &'a Draft, place: usize, left: usize, seen: usize, wanted: Option<usize>, rng: &'a mut Rng, spare: &'a Expr }
impl Walk<'_> {
    /// The part of a node to change, if the node is such a place. 0 is the node itself.
    fn part(&self, e: &Expr, depth: u32) -> Option<usize> {
        match (self.place, &**e) {
            (0, _) => Some(0),
            (1, Const(_, ls)) if !ls.is_empty() => Some(0),
            (1, Sort(_) | Unit(_) | Triv(_) | Empty(_) | SEmpty(_)) => Some(0),
            (2, Var(_)) if depth > 1 => Some(0),
            (3, Lam(..)) => Some(1),
            (4, ElimNat(..) | J(..) | ElimEmpty(..) | ElimSEmpty(..) | ElimSquash(..)) => Some(1),
            (4, App(..)) => {
                let (head, args) = e.spine();
                let Const(id, _) = &**head else { return None };
                matches!(self.env.decl(*id).ok()?.kind, Kind::Rec { params, .. } if args.len() == params + 1).then_some(2)
            }
            (5, Id(..) | SEq(..)) => Some(1 + depth as usize % 3),
            (6, MkSquash(..)) => Some(2),
            (6, Squash(_) | UnsquashEmpty(_)) => Some(1),
            (7, Pair(..)) => Some(1 + depth as usize % 3),
            (8, App(..)) => Some(2),
            _ => None,
        }
    }
    fn go(&mut self, e: &Expr, depth: u32) -> Expr {
        if self.left == 0 { return e.clone() }
        self.left -= 1;
        if let Some(part) = self.part(e, depth) {
            self.seen += 1;
            if self.wanted == Some(self.seen - 1) {
                self.left = 0;
                let mut i = 0;
                if part == 0 { return self.change(e) }
                return e.map(&mut (), |_, x, _| { i += 1; Ok(if i == part { self.change(x) } else { x.clone() }) }, |_, l| Ok(l.clone())).unwrap().expr();
            }
        }
        e.map(&mut (), |_, x, d| Ok(self.go(x, depth + d)), |_, l| Ok(l.clone())).unwrap().expr()
    }
    fn change(&mut self, e: &Expr) -> Expr {
        let mut kids = vec![];
        e.map(&mut (), |_, x, _| { kids.push(x.clone()); Ok(x.clone()) }, |_, l| Ok(l.clone())).unwrap();
        // Half of the time further inside, where less of the rest notices.
        if !kids.is_empty() && self.rng.below(2) == 0 {
            let (at, mut i) = (self.rng.below(kids.len()), 0);
            let new = self.change(&kids[at]);
            return e.map(&mut (), |_, x, _| { i += 1; Ok(if i == at + 1 { new.clone() } else { x.clone() }) }, |_, l| Ok(l.clone())).unwrap().expr();
        }
        let other = |l: &L, rng: &mut Rng| if rng.below(3) == 0 { L::zero() } else { l.succ().unwrap() };
        match (&**e, self.rng.below(5)) {
            (Var(i), 0..=3) => Var(if self.rng.below(2) == 0 { i + 1 } else { i.saturating_sub(1) }).expr(),
            (NatLit(n), 0..=3) => NatLit(n ^ 1).expr(),
            (Zero, 0..=3) => NatLit(1).expr(),
            (Sort(l), 0..=3) => Sort(other(l, self.rng)).expr(),
            (Unit(l), 0..=3) => Unit(other(l, self.rng)).expr(),
            (Triv(l), 0..=3) => Triv(other(l, self.rng)).expr(),
            (Empty(l), 0..=3) => Empty(other(l, self.rng)).expr(),
            (Const(c, ls), k @ 0..=3) if !ls.is_empty() && (k < 2 || self.place == 1) => {
                let (mut ls, i) = (ls.clone(), self.rng.below(ls.len()));
                ls[i] = other(&ls[i], self.rng);
                Const(*c, ls).expr()
            }
            (Const(c, ls), 2 | 3) => Const(if self.rng.below(2) == 0 { c + 1 } else { c.saturating_sub(1) }, ls.clone()).expr(),
            // Written differently, and equal.
            (_, 0) => App(Lam(Nat.expr(), Fuel::new(u64::MAX).shift(e, 1, 0).unwrap()).expr(), Zero.expr()).expr(),
            (_, 1) if !kids.is_empty() => kids[self.rng.below(kids.len())].clone(),
            (_, 2) if kids.len() > 1 => {
                let (k, mut i) = (self.rng.below(kids.len() - 1), 0);
                e.map(&mut (), |_, _, _| { i += 1; Ok(kids[if i == k + 1 { k + 1 } else if i == k + 2 { k } else { i - 1 }].clone()) }, |_, l| Ok(l.clone())).unwrap().expr()
            }
            _ => self.spare.clone(),
        }
    }
}
fn damage(env: &Draft, e: &Expr, place: usize, rng: &mut Rng, spare: &Expr) -> Option<Expr> {
    let mut walk = Walk { env, place, left: LOOK, seen: 0, wanted: None, rng, spare };
    walk.go(e, 0);
    if walk.seen == 0 { return None }
    let wanted = walk.rng.below(walk.seen);
    (walk.left, walk.seen, walk.wanted) = (LOOK, 0, Some(wanted));
    let new = walk.go(e, 0);
    (new != *e).then_some(new)
}

/// Checks a declaration after all of the library.
#[cfg(not(feature = "fast"))]
struct Judge<'a>(&'a Draft);
#[cfg(not(feature = "fast"))]
impl<'a> Judge<'a> {
    fn library(env: &'a Draft, _: &[Decl]) -> Self { Judge(env) }
    fn another(&self) -> Self { Judge(self.0) }
    fn says(&mut self, d: &Decl, fuel: u64) -> Result<()> { self.0.check_decl(d, fuel).map(|_| ()) }
}
#[cfg(feature = "fast")]
struct Judge(k1_arena::Arena);
#[cfg(feature = "fast")]
impl Judge {
    /// The definitions are checked, and of a theorem only the statement.
    fn library(_: &Draft, decls: &[Decl]) -> Self {
        let statements: Vec<_> = decls.iter().map(|d| match d {
            Decl::Def { univ_params, ty, reducible: false, .. } => Decl::Axiom { univ_params: *univ_params, ty: ty.clone() },
            d => d.clone(),
        }).collect();
        let all = wire::Limits { nodes: u32::MAX, elements: u32::MAX, offsets: u32::MAX, declarations: u32::MAX, fuel: u64::MAX };
        Judge(k1_arena::Arena::from_wire(&wire::encode(&statements).unwrap(), all, true).unwrap())
    }
    fn another(&self) -> Self { Judge(self.0.copy()) }
    fn says(&mut self, d: &Decl, fuel: u64) -> Result<()> {
        let Decl::Def { univ_params, ty, body, .. } = d else { unreachable!() };
        // Typing this checks the type, and then the body against it.
        let claim = App(Lam(ty.clone(), Zero.expr()).expr(), body.clone()).expr();
        let mark = self.0.checkpoint();
        let says = self.0.import(&claim).and_then(|e| self.0.whnf(*univ_params, e, fuel)).map(|_| ());
        self.0.rewind(mark).unwrap();
        says
    }
}

fn main() { nesting::deep(run) }
fn run() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let all = wire::Limits { nodes: u32::MAX, elements: u32::MAX, offsets: u32::MAX, declarations: u32::MAX, fuel: u64::MAX };
    let decls = wire::decode_within(&fs::read(&args[0]).unwrap(), all).unwrap();
    let fuel: u64 = args[1].parse().unwrap();
    let numbers: Vec<u64> = match args.len() {
        4 => fs::read_to_string(&args[2]).unwrap().split_whitespace().map(|n| n.parse().unwrap()).collect(),
        _ => { let from: u64 = args[2].parse().unwrap(); (from..from + args[3].parse::<u64>().unwrap()).collect() }
    };
    // The library is taken as it is. Only what is damaged is checked.
    let mut env = Draft::default();
    for d in &decls {
        match d {
            Decl::Def { .. } => { let id = env.len() as u32; env.assume(id, d.clone()).unwrap(); }
            _ => { env.add(d, u64::MAX).unwrap(); }
        }
    }
    let defs: Vec<_> = decls.iter().filter_map(|d| match d { Decl::Def { univ_params, ty, body, .. } => Some((*univ_params, ty, body)), _ => None }).collect();
    let (next, out, written) = (AtomicUsize::new(0), Mutex::new(BTreeMap::new()), Mutex::new(BTreeMap::new()));
    let write = args.last().unwrap().ends_with(".k1");
    let judge = Judge::library(&env, if write { &[] } else { &decls });
    thread::scope(|s| for _ in 0..thread::available_parallelism().map_or(1, |n| n.get()) {
        let mut judge = judge.another();
        let (env, defs, numbers, next, out, written) = (&env, &defs, &numbers, &next, &out, &written);
        nesting::spawn(s, move || while let Some(&n) = numbers.get(next.fetch_add(1, Relaxed)) {
            let mut rng = Rng(n.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
            for _ in 0..5 { rng.below(1); }
            let place = n as usize % PLACES.len();
            // Not every declaration has a pair or bars.
            let made = (0..100).find_map(|_| {
                let (univ_params, ty, body) = defs[rng.below(defs.len())];
                let (_, spare, _) = defs[rng.below(defs.len())];
                // Damage the type or the proof. Or say that the proof and a damaged one are
                // equal, which compares the two at once.
                match rng.below(3) {
                    0 => damage(env, ty, place, &mut rng, spare).map(|ty| (ty, body.clone())),
                    1 => damage(env, body, place, &mut rng, spare).map(|body| (ty.clone(), body)),
                    _ => damage(env, body, place, &mut rng, spare).map(|other| (Id(ty.clone(), body.clone(), other).expr(), Refl(ty.clone(), body.clone()).expr())),
                }.map(|(ty, body)| Decl::Def { univ_params, ty, body, reducible: false })
            });
            let Some(d) = made else { continue };
            if write { written.lock().unwrap().insert(n, d); continue }
            let says = match judge.says(&d, fuel) {
                Ok(_) => "accepts",
                Err(Error::Fuel | Error::Depth | Error::Overflow) => "stops",
                Err(_) => "refuses",
            };
            out.lock().unwrap().insert(n, format!("{n} {says} {}\n", PLACES[place]));
        });
    });
    if write {
        let all: Vec<_> = decls.iter().cloned().chain(written.into_inner().unwrap().into_values()).collect();
        return fs::write(args.last().unwrap(), wire::encode(&all).unwrap()).unwrap()
    }
    fs::write(args.last().unwrap(), out.into_inner().unwrap().into_values().collect::<String>()).unwrap();
}
