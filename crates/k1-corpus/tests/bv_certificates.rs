//! `bv_decide` takes a refutation from an untrusted solver. Damage one inside
//! a finished proof, and the kernel must refuse the proof for that reason.
//!
//! Only the fast kernel takes part. The small one checks the theorems about
//! certificates, but reaches its nesting limit when it runs one, because it
//! works on the bits of a word one at a time.
#![forbid(unsafe_code)]

use heather_k1_modules::files;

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
            module.enter(&file.name);
            module.extend_with(&ast, |d| batch.push(d)).unwrap_or_else(|e| panic!("{}: {}", file.name, e.message));
            decls.extend(module.reference_batch(start, &batch).unwrap());
        }
        let Some(Decl::Def { ty, body, .. }) = decls.last().cloned() else { panic!("no proof") };
        let limits = wire::Limits { fuel: FUEL, ..Default::default() };
        let kernel = Arena::from_wire(&wire::encode(&decls).unwrap(), limits, true).unwrap();
        Self { module, kernel, ty, proof: body }
    }

    fn constant(&self, name: &str) -> Expr {
        // A compact import must load the helpers for both forms of a certificate.
        if name.starts_with("BvDecide::") {
            assert!(Module::bv_names().any(|n| n == name), "missing from bv_names: {name}");
        }
        Const(self.module.lookup(name).unwrap(), vec![]).expr()
    }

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

    fn conclusion(&self) -> Vec<Expr> {
        self.uses(&self.constant("BvDecide::conclude_packed")).pop().unwrap().spine().1
    }

    /// Write the last direct derivation as a Step too, so the same
    /// mutations exercise both ways of passing clauses to the checker.
    fn with_step(&self) -> Expr {
        let last = self.conclusion()[8].clone();
        let (head, args) = last.spine();
        if head == &self.constant("BvDecide::outcome") { return self.proof.clone() }
        assert_eq!(head, &self.constant("BvDecide::learn"));
        let [problem, branch, clause] = args.as_slice() else { panic!("expected a direct derivation") };
        let given = |c: &Expr| self.constant("BvDecide::Given").apps([problem.clone(), c.clone()]);
        let mut hints = self.constant("BvDecide::NoHint").app(problem.clone());
        let mut branch = branch.clone();
        let goal = loop {
            let (head, args) = branch.spine();
            if head == &self.constant("BvDecide::assume") { break args[1].clone() }
            assert_eq!(head, &self.constant("BvDecide::propagate"));
            let hint = self.constant("BvDecide::Hint").apps([problem.clone(), given(&args[2]), args[3].clone()]);
            hints = self.constant("BvDecide::Both").apps([problem.clone(), hint, hints]);
            branch = args[1].clone();
        };
        let step = self.constant("BvDecide::Step").apps([problem.clone(), goal, hints, given(clause)]);
        let other = self.uses(&self.constant("BvDecide::either")).pop().unwrap();
        self.replaced(&last, &self.constant("BvDecide::outcome").apps([problem.clone(), other, step]))
    }

    /// Add one more step to the small proof. It learns the empty clause
    /// from the previous step via the tree, as a long chain would.
    fn refer_to_the_last_step(&self) -> Expr {
        let last = self.conclusion()[8].clone();
        let (head, args) = last.spine();
        assert_eq!(head, &self.constant("BvDecide::outcome"));
        let [problem, other, step] = args.as_slice() else { panic!("expected a learned clause") };
        let way = self.constant("BvDecide::First").app(self.constant("BvDecide::Here"));
        let earlier = self.constant("BvDecide::Earlier").apps([problem.clone(), way]);
        let none = self.constant("BvDecide::NoHint").app(problem.clone());
        let again = self.constant("BvDecide::Step").apps([problem.clone(), NatLit(0).expr(), none, earlier]);
        let both = self.constant("BvDecide::Then").apps([problem.clone(), step.clone(), again]);
        self.replaced(&last, &head.apps([problem.clone(), other.clone(), both]))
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
        // Every slot should go to the right branch at a split at zero.
        // Swap the branches. The slots now claim wires one place too far
        // along, including in the statement of the final problem.
        let place = c.conclusion()[7].clone();
        let shifted = c.constant("BvDecide::offset").app(NatLit(1).expr());
        let divide = c.constant("BvDecide::divide").app(NatLit(0).expr());
        let right = divide.apps([shifted.clone(), place.clone()]);
        let wrong = divide.apps([place.clone(), shifted]);
        assert_eq!(c.check(&c.replaced(&place, &right)), Ok(()));
        assert_eq!(c.check(&c.replaced(&place, &wrong)), Err(Error::Mismatch));
        // Skip a propagation or start from the wrong clause.
        let learned = c.uses(&c.constant("BvDecide::learn"));
        assert!(learned.len() + c.uses(&c.constant("BvDecide::outcome")).len() > 1);
        c.damage("BvDecide::propagate", |_, args| args[1].clone());
        c.damage("BvDecide::assume", |c, args| {
            let set = match &*args[1] { NatLit(n) => n ^ 1, _ => 1 };
            c.constant("BvDecide::assume").apps([args[0].clone(), NatLit(set).expr()])
        });
        let other = c.uses(&c.constant("BvDecide::either")).pop().unwrap();
        c.damage("BvDecide::learn", |_, _| other.clone());
        // The same hints in a Step.
        let step = c.with_step();
        assert_eq!(c.check(&step), Ok(()));
        c.proof = step;
        // Leave a hint out.
        c.damage("BvDecide::Hint", |c, args| c.constant("BvDecide::NoHint").app(args[0].clone()));
        // Learn another clause than the hints lead to.
        c.damage("BvDecide::Step", |c, args| {
            let set = match &*args[1] { NatLit(n) => n ^ 1, _ => 1 };
            c.constant("BvDecide::Step").apps([args[0].clone(), NatLit(set).expr(), args[2].clone(), args[3].clone()])
        });
        // Replace a directly shared clause with the fallback clause.
        c.damage("BvDecide::outcome", |_, args| args[1].clone());
        // Say that a clause makes the opposite literal true.
        c.damage("BvDecide::yes", |c, args| c.constant("BvDecide::no").apps(args.iter().cloned()));
        c.damage("BvDecide::no", |c, args| c.constant("BvDecide::yes").apps(args.iter().cloned()));
        // Read the output of a gate the other way around.
        c.damage("BvDecide::Says", |c, args| {
            let [no, yes] = ["false", "true"].map(|b| c.constant(b));
            c.constant("BvDecide::Says").app(if args[0] == yes { no } else { yes })
        });
        // The same proof with a tree reference. Point it at another clause.
        let longer = c.refer_to_the_last_step();
        assert_eq!(c.check(&longer), Ok(()));
        c.proof = longer;
        c.damage("BvDecide::First", |c, args| c.constant("BvDecide::Second").app(args[0].clone()));
    }).unwrap().join().unwrap();
}
