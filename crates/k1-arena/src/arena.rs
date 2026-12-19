use std::{
    collections::{HashMap, HashSet},
    hash::{DefaultHasher, Hash, Hasher},
};
#[path = "check.rs"]
pub mod check;
#[path = "convert.rs"]
mod convert;
#[path = "wire.rs"]
mod wire;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct ExprId(u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct LevelId(u32);

macro_rules! tags {
    ($($name:ident),*) => {
        #[derive(Clone,Copy,Debug,PartialEq,Eq,Hash)]
        #[repr(u32)]
        pub enum Tag { $($name),* }
        impl Tag {
            pub const ALL: &[Tag] = &[$($name),*];
        }
    };
}
#[rustfmt::skip]
tags!(Var, Const, Sort, Pi, Lam, App, Sigma, Pair, Fst, Snd, Unit, Triv, Empty,
      ElimEmpty, Id, Refl, J, SEq, SRefl, SEmpty, ElimSEmpty, Squash, MkSquash,
      ElimSquash, UnsquashEmpty, Nat, Zero, Succ, NatLit, ElimNat);
use Tag::*;

impl Tag {
    fn arity(self) -> usize {
        match self {
            Var | Const | Sort | Unit | Triv | Empty | SEmpty | Nat | Zero | NatLit => 0,
            Fst | Snd | Squash | UnsquashEmpty | Succ => 1,
            Pi | Lam | App | Sigma | Refl | SRefl | MkSquash | ElimEmpty | ElimSEmpty => 2,
            Pair | Id | SEq | J | ElimSquash => 3,
            ElimNat => 4,
        }
    }
    fn binds(self, i: usize) -> u32 {
        u32::from(i == 1 && matches!(self, Pi | Lam | Sigma))
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Node {
    pub tag: Tag,
    pub loose_bvars: u32,
    pub operands: [u32; 4],
}
impl Node {
    pub fn children(&self) -> impl Iterator<Item = ExprId> + '_ {
        self.operands[..self.tag.arity()]
            .iter()
            .copied()
            .map(ExprId)
    }
}
type Row = [u32; 4];
const _: () = {
    assert!(size_of::<Node>() == 24);
    assert!(size_of::<ExprId>() == 4);
    assert!(size_of::<LevelId>() == 4);
    assert!(size_of::<Row>() == 16);
};

enum Probe {
    Level(u64),
    Expr(u64),
}

#[derive(Default)]
pub struct Arena {
    nodes: Vec<Node>,
    prefix: Vec<check::Entry>,
    nat_types: Option<(ExprId, ExprId)>,
    kinds: HashMap<u32, check::Kind>,
    // Exact probe keys inserted during a checker transaction.
    undo: Option<Vec<Probe>>,
    hashes: Vec<u64>,
    levels: Vec<Row>,
    offsets: Vec<Row>,
    args: Vec<u32>,
    level_ids: HashMap<u64, LevelId>,
    intern: Option<HashMap<u64, ExprId>>,
}
fn word(n: usize) -> u32 {
    n.try_into().expect("arena exceeds u32 capacity")
}
fn wide(lo: u32, hi: u32) -> u64 {
    lo as u64 | ((hi as u64) << 32)
}

impl Arena {
    pub fn new(intern: bool) -> Self {
        Self {
            intern: intern.then(HashMap::new),
            ..Self::default()
        }
    }
    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }
    pub fn view(&self, id: ExprId) -> Node {
        self.nodes[id.0 as usize]
    }
    pub fn structural_hash(&self, id: ExprId) -> u64 {
        self.hashes[id.0 as usize]
    }
    pub fn literal(&mut self, n: u64) -> ExprId {
        self.push(NatLit, [n as u32, (n >> 32) as u32, 0, 0], &[])
    }
    /// Construct a universe-indexed leaf using an arena-local level.
    pub fn at_level(&mut self, tag: Tag, l: LevelId) -> ExprId {
        assert!(matches!(tag, Sort | Unit | Triv | Empty | SEmpty));
        self.push(tag, [l.0, 0, 0, 0], &[])
    }
    pub fn constant(&mut self, id: u32, levels: &[LevelId]) -> ExprId {
        let args: Vec<_> = levels.iter().map(|l| l.0).collect();
        self.push(Const, [id, 0, 0, 0], &args)
    }
    pub fn var(&mut self, i: u32) -> Option<ExprId> {
        i.checked_add(1)?;
        Some(self.push(Var, [i, 0, 0, 0], &[]))
    }
    /// Construct a former with only expression operands. Panics for
    /// incorrect arity, payload tags or out-of-range IDs.
    pub fn make(&mut self, tag: Tag, kids: &[ExprId]) -> ExprId {
        assert!(matches!(tag, Nat | Zero) || tag.arity() > 0);
        assert_eq!(tag.arity(), kids.len());
        let mut a = [0; 4];
        for (slot, id) in a.iter_mut().zip(kids) {
            *slot = id.0;
        }
        self.push(tag, a, &[])
    }
    fn arguments(&self, n: Node) -> &[u32] {
        let [_, start, len, _] = n.operands;
        &self.args[start as usize..][..len as usize]
    }
    fn push(&mut self, tag: Tag, mut a: Row, args: &[u32]) -> ExprId {
        let mut h = DefaultHasher::new();
        tag.hash(&mut h);
        let mut loose = 0;
        if tag == Const {
            a[0].hash(&mut h);
            args.hash(&mut h);
        } else if tag.arity() == 0 {
            a.hash(&mut h);
            if tag == Var {
                loose = a[0] + 1;
            }
        }
        for (i, &x) in a[..tag.arity()].iter().enumerate() {
            let id = ExprId(x);
            self.structural_hash(id).hash(&mut h);
            loose = loose.max(self.view(id).loose_bvars.saturating_sub(tag.binds(i)));
        }
        let hash = h.finish();
        let mut key = hash;
        // Probe past collisions. Earlier interned children and levels
        // already have canonical IDs, so exact operand checks suffice.
        if let Some(index) = &self.intern {
            while let Some(&id) = index.get(&key) {
                let n = self.view(id);
                if n.tag == tag
                    && if tag == Const {
                        n.operands[0] == a[0] && self.arguments(n) == args
                    } else {
                        n.operands == a
                    }
                {
                    return id;
                }
                key = key.wrapping_add(1);
            }
        }
        if tag == Const {
            a[1] = word(self.args.len());
            a[2] = word(args.len());
            self.args.extend_from_slice(args);
        }
        let id = ExprId(word(self.nodes.len()));
        self.nodes.push(Node {
            tag,
            loose_bvars: loose,
            operands: a,
        });
        self.hashes.push(hash);
        if let Some(index) = &mut self.intern {
            index.insert(key, id);
            if let Some(log) = &mut self.undo {
                log.push(Probe::Expr(key));
            }
        }
        id
    }
    pub fn equal(&self, a: ExprId, b: ExprId) -> bool {
        if a == b || self.intern.is_some() {
            return a == b;
        }
        let mut seen = HashSet::new();
        let mut todo = vec![(a, b)];
        while let Some((x, y)) = todo.pop() {
            if x == y || !seen.insert((x, y)) {
                continue;
            }
            let (l, r) = (self.view(x), self.view(y));
            if l.tag != r.tag || self.structural_hash(x) != self.structural_hash(y) {
                return false;
            }
            if l.tag == Const {
                if l.operands[0] != r.operands[0] || self.arguments(l) != self.arguments(r) {
                    return false;
                }
            } else if l.tag.arity() == 0 && l != r {
                return false;
            }
            todo.extend(l.children().zip(r.children()));
        }
        true
    }
    pub fn shift(&mut self, id: ExprId, by: u32, cut: u32) -> Option<ExprId> {
        if by == 0 || self.view(id).loose_bvars <= cut {
            return Some(id);
        }
        self.rewrite(id, cut, Some(by), &[])
    }
    pub fn subst(&mut self, id: ExprId, arg: ExprId) -> Option<ExprId> {
        let n = self.view(id);
        if n.loose_bvars == 0 {
            return Some(id);
        }
        if n.tag == Var && n.operands[0] == 0 {
            return Some(arg);
        }
        self.rewrite(id, 0, None, &[arg])
    }
    // None substitutes at cut. Lifting an open argument schedules a
    // shift on the same worklist, sharing results at equal depths.
    fn rewrite(
        &mut self,
        id: ExprId,
        cut: u32,
        shift: Option<u32>,
        args: &[ExprId],
    ) -> Option<ExprId> {
        let root = (id, cut, shift);
        let mut done = HashMap::new();
        let mut todo = vec![root];
        while let Some(&key @ (x, d, op)) = todo.last() {
            if done.contains_key(&key) {
                todo.pop();
                continue;
            }
            let mut n = self.view(x);
            let out = if n.loose_bvars <= d || op == Some(0) {
                x
            } else if n.tag == Var {
                let i = n.operands[0];
                match op {
                    Some(k) => self.var(i.checked_add(k)?)?,
                    None if i - d >= word(args.len()) => self.var(i - word(args.len()))?,
                    None => {
                        let lift = (args[args.len() - 1 - (i - d) as usize], 0, Some(d));
                        let Some(&v) = done.get(&lift) else {
                            todo.push(lift);
                            continue;
                        };
                        v
                    }
                }
            } else {
                let mut ready = true;
                for (i, v) in n.operands[..n.tag.arity()].iter_mut().enumerate() {
                    let child = (ExprId(*v), d + n.tag.binds(i), op);
                    if let Some(&ExprId(y)) = done.get(&child) {
                        *v = y;
                    } else {
                        ready = false;
                        todo.push(child);
                    }
                }
                if !ready {
                    continue;
                }
                self.push(n.tag, n.operands, &[])
            };
            done.insert(key, out);
            todo.pop();
        }
        Some(done[&root])
    }
}

#[test]
fn hash_collisions() {
    let mut db = Arena::new(true);
    let x = db.var(0).unwrap();
    let mut other = Arena::default();
    let y = other.var(1).unwrap();
    let hash = other.structural_hash(y);
    db.intern.as_mut().unwrap().insert(hash, x);
    let y = db.var(1).unwrap();
    assert_ne!(x, y);
    assert_eq!(db.var(1), Some(y));
    db.intern = None;
    db.hashes.fill(0);
    assert!(!db.equal(x, y));
}
