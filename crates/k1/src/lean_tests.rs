//! `lean/k1/K1/Generated.lean` compares the types and reductions that this kernel gives
//! data types with those of `K1/Declare.lean`. Lean checks the comparison, and the test
//! here checks that the file has what the kernel does today.
use super::*;

/// Prints in the constructors of Lean's `K1.Expr` and `K1.Level`.
struct Lean<T>(T);
impl std::fmt::Display for Lean<&L> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "⟨{}, {:?}⟩", self.0.floor(), self.0.offsets())
    }
}
fn list<T>(items: &[T], show: impl Fn(&T) -> String) -> String {
    format!("[{}]", items.iter().map(show).collect::<Vec<_>>().join(", "))
}
fn levels(ls: &[L]) -> String {
    list(ls, |l| Lean(l).to_string())
}
fn exprs(es: &[Expr]) -> String {
    list(es, |e| Lean(e).to_string())
}
impl std::fmt::Display for Lean<&Expr> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &**self.0 {
            Var(i) => write!(f, ".Var {i}"),
            Const(i, ls) => write!(f, ".Const {i} {}", levels(ls)),
            Sort(l) => write!(f, ".Sort {}", Lean(l)),
            Unit(l) => write!(f, ".Unit {}", Lean(l)),
            Pi(a, b) => write!(f, ".Pi ({}) ({})", Lean(a), Lean(b)),
            Lam(a, b) => write!(f, ".Lam ({}) ({})", Lean(a), Lean(b)),
            App(a, b) => write!(f, ".App ({}) ({})", Lean(a), Lean(b)),
            Id(a, b, c) => write!(f, ".Id ({}) ({}) ({})", Lean(a), Lean(b), Lean(c)),
            Nat => write!(f, ".Nat"),
            Zero => write!(f, ".Zero"),
            Succ(a) => write!(f, ".Succ ({})", Lean(a)),
            e => panic!("the examples don't use {e:?}"),
        }
    }
}

const NONE: &str = "⟨0, []⟩";
fn domains(ts: &[Expr]) -> String {
    list(ts, |t| format!("({}, {NONE})", Lean(t)))
}
fn fields(fs: &[FieldDecl]) -> String {
    list(fs, |f| match f {
        FieldDecl::Plain(t) => format!("(.Plain ({}), {NONE})", Lean(t)),
        FieldDecl::Rec { member, tele, indices } =>
            format!("(.Rec {member} {} {}, {NONE})", exprs(tele), exprs(indices)),
    })
}

/// Distinct variables, so that every shift shows.
fn free(n: usize, from: u32) -> Vec<Expr> {
    (0..n as u32).map(|i| var((from + i) as usize)).collect()
}
fn telescope(mut t: &Expr) -> usize {
    let mut n = 0;
    while let Pi(_, b) = &**t { n += 1; t = b }
    n
}

/// Adds a declaration, and the lines that compare it.
fn compare(out: &mut String, env: &mut Env, name: &str, d: &Decl) {
    use std::fmt::Write;
    let base = env.len() as u32;
    let ids = env.add(d, 1_000_000).unwrap();
    let (k, added, block) = match d {
        Decl::IndBlock(b) => {
            let members = list(&b.members, |m| {
                let ctors = list(&m.ctors, |c| format!("⟨{}, {}⟩", fields(&c.fields), exprs(&c.result_indices)));
                format!("⟨{}, {}, {ctors}⟩", domains(&m.indices), Lean(&m.sort))
            });
            (b.univ_params, if b.eta { "structAdded" } else { "added" },
                format!("IndBlock := ⟨{}, {members}⟩", domains(&b.params)))
        }
        Decl::CoInd(c) => (c.univ_params, "added", format!("CoIndDecl := ⟨{}, {}, {}, {}⟩",
            domains(&c.params), domains(&c.indices), Lean(&c.sort), fields(&c.fields))),
        _ => unreachable!(),
    };
    writeln!(out, "\ndef {name} : {block}\n").unwrap();
    writeln!(out, "#guard ({name}.{added} {base} {k}).count = {}", ids.len()).unwrap();
    for i in ids.clone() {
        let entry = env.decl(i).unwrap();
        let at = i - base;
        writeln!(out, "#guard types ({name}.{added} {base} {k}) {at} =\n  ({}, {})",
            entry.univ_params, Lean(&entry.ty)).unwrap();
    }
    // Every eliminator with every constructor or producer. Most pairs don't fit.
    let own = |i: u32, from| (0..env.decl(i).unwrap().univ_params as u64)
        .map(|j| L::constant(from + j)).collect::<Vec<_>>();
    for i in ids.clone() {
        let target = match env.decl(i).unwrap().kind {
            Kind::Rec { prefix, indices, .. } => prefix + indices,
            Kind::Proj { target, .. } | Kind::StructProj { params: target, .. } => target,
            _ => continue,
        };
        let us = own(i, 10);
        let args = free(target, 100);
        for c in ids.clone() {
            let entry = env.decl(c).unwrap();
            if !matches!(entry.kind, Kind::Ctor { .. } | Kind::Corec { .. }) { continue }
            let n = telescope(&entry.ty);
            let x = Const(c, own(c, 20)).expr().apps(free(n, 200));
            let head = Const(i, us.clone()).expr().apps(args.clone());
            let redex = head.app(x.clone());
            let value = env.checker(0, 1_000_000).whnf(&redex).unwrap();
            let expected = if value == redex { "none".into() } else { format!("some ({})", Lean(&value)) };
            writeln!(out, "#guard ({name}.{added} {base} {k}).rule {} {} {} ({}) =\n  {expected}",
                i - base, levels(&us), exprs(&args), Lean(&x)).unwrap();
        }
    }
}

fn plain(t: Expr) -> FieldDecl {
    FieldDecl::Plain(t)
}
fn rec(member: u16, tele: Vec<Expr>, indices: Vec<Expr>) -> FieldDecl {
    FieldDecl::Rec { member, tele, indices }
}

fn generated() -> String {
    let mut out = String::from("import K1.Declare

/-! Written by `crates/k1/src/lean_tests.rs`. Don't edit it.

The types and reductions that the Rust kernel gives these declarations, compared with
the ones of `Declare.lean`. The declarations use parameters, mutual members, dependent
indices, recursive fields under binders, and data behind recursive fields. -/

namespace K1.Nominal

private def types (a : Added) (i : Nat) :=
  (a.arity i, a.ty i ((List.range (a.arity i)).map Level.param))
");
    let mut env = Env::default();
    // The first global after this one isn't zero, and blocks can mention it.
    let f = Const(0, vec![]).expr();
    env.add(&Decl::Axiom { univ_params: 0, ty: Pi(Nat.expr(), Nat.expr()).expr() }, 1000).unwrap();
    let v = |i| Var(i).expr();
    let (l0, l1) = (L::param(0), L::param(1));
    let both = l0.max(&l1);
    let unit = Unit(l1.clone()).expr();
    // (A : U) (B : A → U) (o : A)
    let params = vec![Sort(l0).expr(), Pi(v(0), Sort(l1).expr()).expr(), v(1)];
    // (a : A) (b : B a)
    let indices = vec![v(2), v(2).app(v(0))];

    let trees = IndBlock {
        eta: false,
        univ_params: 2,
        params: params.clone(),
        members: vec![
            // Tree : (a : A) → B a → U
            IndDecl { indices: indices.clone(), sort: both.clone(), ctors: vec![
                // (a : A) (kids : (b : B a) (u : Unit) (n : Nat) → Row (f n)) (b : B a) : Tree a b
                CtorDecl {
                    fields: vec![plain(v(2)),
                        rec(1, vec![v(2).app(v(0)), unit.clone(), Nat.expr()], vec![f.app(v(0))]),
                        plain(v(3).app(v(1)))],
                    result_indices: vec![v(2), v(0)],
                },
            ] },
            // Row : Nat → U
            IndDecl { indices: vec![Nat.expr()], sort: both.clone(), ctors: vec![
                CtorDecl { fields: vec![], result_indices: vec![Zero.expr()] },
                // (n : Nat) (rest : Nat → Row n) (a : A) (more : (b : B o) → Tree o b)
                //   (e : Id A a o) : Row (Succ n)
                CtorDecl {
                    fields: vec![plain(Nat.expr()), rec(1, vec![Nat.expr()], vec![v(1)]), plain(v(4)),
                        rec(0, vec![v(4).app(v(3))], vec![v(4), v(0)]),
                        plain(Id(v(6), v(1), v(4)).expr())],
                    result_indices: vec![Succ(v(4)).expr()],
                },
            ] },
        ],
    };
    compare(&mut out, &mut env, "trees", &Decl::IndBlock(trees));

    // (fst : A) (snd : B fst) (third : Id A fst o)
    let sigma = IndBlock {
        eta: true,
        univ_params: 2,
        params: params.clone(),
        members: vec![IndDecl { indices: vec![], sort: both.clone(), ctors: vec![CtorDecl {
            fields: vec![plain(v(2)), plain(v(2).app(v(0))), plain(Id(v(4), v(1), v(2)).expr())],
            result_indices: vec![],
        }] }],
    };
    compare(&mut out, &mut env, "sigma", &Decl::IndBlock(sigma));

    // Machine : (a : A) → B a → U, with an output, a reaction to every input, and a reset
    let machine = CoIndDecl {
        univ_params: 2,
        params,
        indices,
        sort: both,
        fields: vec![plain(Id(v(4), v(1), v(2)).expr()),
            rec(0, vec![v(3).app(v(1)), unit, Nat.expr()], vec![v(4), v(2)]),
            rec(0, vec![], vec![v(1), v(0)])],
    };
    compare(&mut out, &mut env, "machine", &Decl::CoInd(machine));
    out + "\nend K1.Nominal\n"
}

#[test]
fn lean_has_the_same_types_and_reductions() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/k1/K1/Generated.lean");
    let new = generated();
    if std::env::var_os("HEATHER_WRITE_LEAN").is_some() {
        std::fs::write(path, &new).unwrap();
    }
    let old = std::fs::read_to_string(path).unwrap_or_default();
    assert!(old == new, "lean/k1/K1/Generated.lean isn't what this kernel does. Write it \
        with HEATHER_WRITE_LEAN=1, and run `lake build` in lean/k1 to compare");
}
