//! `bv_decide` takes a refutation from an untrusted solver. Damage one inside
//! a finished proof, and the kernel must refuse the proof for that reason.
//!
//! Only the fast kernel takes part. The small one checks the theorems about
//! certificates, but reaches its nesting limit when it runs one, because it
//! works on the bits of a word one at a time.
#![forbid(unsafe_code)]

#[path = "../../k1-modules/src/files.rs"]
#[allow(dead_code)]
mod files;

use heather_elab_v2_arena::Module;
use heather_k1::{Decl, Error, Expr, Node::*, hash::HashMap, wire};
use heather_syntax_v2::parse_file;
use k1_arena::Arena;
use std::path::Path;

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib");
const FUEL: u64 = 100_000_000;
const GOAL: &str = "
theorem goal(x, y: BitVec(4), h: BitVec::unsigned_lt(x, y)): BitVec::unsigned_lt(y, x) → Empty { by bv_decide }";

/// A finished proof, and the kernel with everything it needs.
struct Certificates { module: Module, kernel: Arena, ty: Expr, proof: Expr }

impl Certificates {
    fn new() -> Self {
        let root = Path::new(ROOT);
        let mut module = Module::with_interning(true);
        let mut decls = vec![];
        let entry = root.join("std/tactic/bv_decide.hthr");
        let source = format!("import std::data::bitvec::core;\n{}{GOAL}", std::fs::read_to_string(&entry).unwrap());
        for file in files::discover(&entry, Some(root), source).unwrap() {
            let mut ast = parse_file(&file.text);
            ast.roots.drain(..file.imports.len());
            let (start, mut batch) = (module.len(), vec![]);
            module.extend_with(&ast, |d| batch.push(d)).unwrap_or_else(|e| panic!("{}: {}", file.name, e.message));
            decls.extend(module.reference_batch(start, &batch).unwrap());
        }
        let Some(Decl::Def { ty, body, .. }) = decls.last().cloned() else { panic!("no proof") };
        let limits = wire::Limits { fuel: FUEL, ..Default::default() };
        let kernel = Arena::from_wire(&wire::encode(&decls).unwrap(), limits, true).unwrap();
        Self { module, kernel, ty, proof: body }
    }

    fn constant(&self, name: &str) -> Expr { Const(self.module.lookup(name).unwrap(), vec![]).expr() }

    fn check(&mut self, proof: &Expr) -> Result<(), Error> {
        let claim = App(Lam(self.ty.clone(), Zero.expr()).expr(), proof.clone()).expr();
        let mark = self.kernel.checkpoint();
        let result = self.kernel.import(&claim).and_then(|e| self.kernel.whnf(0, e, FUEL)).map(|_| ());
        self.kernel.rewind(mark).unwrap();
        result
    }

    /// Every use of `head` in the proof, each once.
    fn uses(&self, head: &Expr) -> Vec<Expr> {
        let (mut seen, mut found) = (HashMap::default(), vec![]);
        let mut todo = vec![self.proof.clone()];
        while let Some(x) = todo.pop() {
            if seen.insert(x.clone(), ()).is_some() { continue }
            if matches!(&*x, App(..)) && x.spine().0 == head { found.push(x.clone()) }
            x.map(&mut todo, |todo, y, _| { todo.push(y.clone()); Ok(y.clone()) }, |_, l| Ok(l.clone())).unwrap();
        }
        // Without the arguments, a use is only the start of a longer one.
        let whole = found.iter().map(|x| x.spine().1.len()).max().unwrap_or(0);
        found.retain(|x| x.spine().1.len() == whole);
        found
    }

    fn replaced(&self, old: &Expr, new: &Expr) -> Expr {
        fn go(x: &Expr, done: &mut HashMap<Expr, Expr>) -> Expr {
            if let Some(y) = done.get(x) { return y.clone() }
            let y = x.map(done, |done, y, _| Ok(go(y, done)), |_, l| Ok(l.clone())).unwrap().expr();
            done.insert(x.clone(), y.clone());
            y
        }
        go(&self.proof, &mut HashMap::from_iter([(old.clone(), new.clone())]))
    }

    /// Damage each use of `head`. Every time, the last clause no longer comes
    /// out empty, so the kernel refuses to take it for the empty one.
    fn damage(&mut self, head: &str, change: impl Fn(&Self, &[Expr]) -> Expr) {
        let uses = self.uses(&self.constant(head));
        assert!(!uses.is_empty(), "no {head}");
        for (i, x) in uses.iter().enumerate() {
            let new = change(self, &x.spine().1);
            assert_eq!(self.check(&self.replaced(x, &new)), Err(Error::Mismatch), "{head}, use {i}");
        }
    }
}

#[test]
fn damaged_certificates_are_refused() {
    std::thread::Builder::new().stack_size(128 << 20).spawn(|| {
        let mut c = Certificates::new();
        let whole = c.proof.clone();
        assert_eq!(c.check(&whole), Ok(()));
        // Leave a hint out.
        c.damage("BvDecide::Hint", |c, args| c.constant("BvDecide::NoHint").app(args[0].clone()));
        // Learn another clause than the hints lead to.
        c.damage("BvDecide::Step", |c, args| {
            let set = match &*args[1] { NatLit(n) => n ^ 1, _ => 1 };
            c.constant("BvDecide::Step").apps([args[0].clone(), NatLit(set).expr(), args[2].clone(), args[3].clone()])
        });
        // Point to another clause.
        c.damage("BvDecide::First", |c, args| c.constant("BvDecide::Second").app(args[0].clone()));
        // Say that a clause makes the opposite literal true.
        c.damage("BvDecide::yes", |c, args| c.constant("BvDecide::no").apps(args.iter().cloned()));
        c.damage("BvDecide::no", |c, args| c.constant("BvDecide::yes").apps(args.iter().cloned()));
        // Read the output of a gate the other way around.
        c.damage("BvDecide::Says", |c, args| {
            let [no, yes] = ["false", "true"].map(|b| c.constant(b));
            c.constant("BvDecide::Says").app(if args[0] == yes { no } else { yes })
        });
    }).unwrap().join().unwrap();
}
