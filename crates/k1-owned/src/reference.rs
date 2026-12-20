//! Closed, replayable source definitions for the supported exports.
use super::{OwnedIr, Param, Premise};
use heather_k1::{
    CtorDecl, Decl, Env, Expr, FieldDecl::*, IndBlock, IndDecl, LevelExpr as L, Node::*, wire,
};
use heather_k1_codegen::{self as cg, AbiType, C99Module, ExportSpec, Program};
use std::{
    io::Write,
    process::{Command, Stdio},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kernel {
    Sum,
    CountZero,
    FindZero,
    FillU64,
    AddInplace,
    CopySlice,
    ReverseInplace,
}
pub const MUTABLE: [Kernel; 4] = [
    Kernel::FillU64, Kernel::AddInplace, Kernel::CopySlice, Kernel::ReverseInplace,
];
pub const ALL: [Kernel; 7] = [
    Kernel::Sum, Kernel::CountZero, Kernel::FindZero, Kernel::FillU64,
    Kernel::AddInplace, Kernel::CopySlice, Kernel::ReverseInplace,
];
pub const SCALAR: [Kernel; 3] = [Kernel::Sum, Kernel::CountZero, Kernel::FindZero];
fn c(i: u32) -> Expr {
    Const(i, vec![]).expr()
}
fn v(i: u32) -> Expr {
    Var(i).expr()
}
fn list() -> Expr {
    c(0).app(Nat.expr())
}
fn lam(t: Expr, b: Expr) -> Expr {
    Lam(t, b).expr()
}
fn fun(b: Expr) -> Expr {
    lam(Nat.expr(), b)
}
fn cons(x: u64, xs: Expr) -> Expr {
    c(2).apps([Nat.expr(), NatLit(x).expr(), xs])
}
fn nil() -> Expr {
    c(1).app(Nat.expr())
}
fn input(xs: &[u64]) -> Expr {
    xs.iter().rev().fold(nil(), |t, &x| cons(x, t))
}
fn scalar(k: Kernel) -> Expr {
    // List fold arm locals: ih, tail, head. Inside the Nat step two
    // further binders are in scope (Nat induction result and predecessor).
    let (base, zero, step) = match k {
        Kernel::Sum => (v(0), v(0), Succ(v(0)).expr()),
        Kernel::CountZero => (Zero.expr(), Succ(v(0)).expr(), v(2)),
        Kernel::FindZero => (Zero.expr(), Zero.expr(), Succ(v(2)).expr()),
        _ => unreachable!(),
    };
    let arm = ElimNat(fun(Nat.expr()), zero, fun(fun(step)), v(2)).expr();
    let fold = Const(3, vec![L::zero()]).expr().apps([
        Nat.expr(),
        lam(list(), Nat.expr()),
        base,
        fun(lam(list(), fun(arm))),
        v(u32::from(k == Kernel::Sum)),
    ]);
    lam(list(), if k == Kernel::Sum { fun(fold) } else { fold })
}

// Each transform returns the complete new destination as a pure List Nat.
fn transform(k: Kernel) -> Expr {
    let fold = Const(3, vec![L::zero()]).expr().app(Nat.expr());
    let prepend = |x, xs| c(2).apps([Nat.expr(), x, xs]);
    match k {
        Kernel::CopySlice => lam(list(), lam(list(), v(0))),
        Kernel::FillU64 | Kernel::AddInplace => {
            // xs, scalar, head, tail, ih. Iterate over the scalar for addition.
            let x = if k == Kernel::FillU64 { v(3) } else { add(v(2), v(3)) };
            let step = fun(lam(list(), lam(list(), prepend(x, v(0)))));
            lam(list(), fun(fold.apps([lam(list(), list()), nil(), step, v(1)])))
        }
        Kernel::ReverseInplace => {
            // fold xs acc = reverse(xs) ++ acc
            let ty = pi(list(), list());
            let step = fun(lam(list(), lam(ty.clone(),
                lam(list(), v(1).app(prepend(v(3), v(0)))))));
            lam(list(), fold.apps([lam(list(), ty), lam(list(), v(0)), step, v(0), nil()]))
        }
        _ => unreachable!(),
    }
}
fn source(k: Kernel) -> (Env, Expr, Vec<u8>) {
    let ctor = |fields| CtorDecl {
        fields,
        result_indices: vec![],
    };
    let data = Decl::IndBlock(IndBlock {
        univ_params: 0,
        params: vec![Sort(L::zero()).expr()],
        members: vec![IndDecl {
            indices: vec![],
            sort: L::zero(),
            ctors: vec![
                ctor(vec![]),
                ctor(vec![
                    Plain(v(0)),
                    Rec {
                        member: 0,
                        tele: vec![],
                        indices: vec![],
                    },
                ]),
            ],
        }],
    });
    let body = if MUTABLE.contains(&k) { transform(k) } else { scalar(k) };
    let mut env = Env::default();
    env.add(&data, 1000000).unwrap();
    let def = Decl::Def {
        univ_params: 0,
        ty: env.infer(0, &body, 1000000).unwrap(),
        body,
        reducible: true,
    };
    let id = env.add(&def, 1000000).unwrap().start;
    let mut decls = vec![data, def];
    if k == Kernel::Sum {
        sum_proofs(&mut env, &mut decls)
    }
    let bytes = wire::encode(&decls).unwrap();
    (
        wire::replay(&bytes, wire::Limits::default()).unwrap(),
        c(id),
        bytes,
    )
}
impl Kernel {
    pub fn name(self) -> &'static str {
        match self {
            Self::Sum => "sum",
            Self::CountZero => "count_zero",
            Self::FindZero => "find_zero",
            Self::FillU64 => "fill_u64",
            Self::AddInplace => "add_inplace",
            Self::CopySlice => "copy_slice",
            Self::ReverseInplace => "reverse_inplace",
        }
    }
    pub fn ir(self) -> OwnedIr {
        use super::{Expr::*, Index, Stmt::*, Witness};
        let read = Read(0, Index::Loop, Some(Witness::LoopBound));
        let zero = Eq(Box::new(read.clone()), Box::new(Lit(0)));
        let mut ir = OwnedIr {
            symbol: format!("owned_{}", self.name()),
            params: vec![Param::Shared],
            proofs: vec![],
            body: vec![],
            result: Acc,
        };
        if MUTABLE.contains(&self) {
            ir.params[0] = Param::Exclusive;
            ir.result = Len(0);
        }
        let bound = Some(Witness::LoopBound);
        let write = |e| Write(0, Index::Loop, bound, e);
        let step = match self {
            Self::FillU64 | Self::AddInplace => {
                ir.params.push(Param::Word);
                write(if self == Self::FillU64 {
                    Arg(1)
                } else {
                    Add(Box::new(read), Box::new(Arg(1)))
                })
            }
            Self::CopySlice => {
                ir.params.push(Param::Shared);
                ir.proofs.push(Premise::SameLength(0, 1));
                write(Read(1, Index::Loop, Some(Witness::Proof(0))))
            }
            Self::ReverseInplace => {
                ir.body.push(FirstHalf(0, vec![
                    Set(read),
                    write(Read(0, Index::Mirror, bound)),
                    Write(0, Index::Mirror, bound, Acc),
                ]));
                return ir;
            }
            Self::Sum => {
                ir.params.push(Param::Word);
                ir.proofs.push(Premise::SumFits { slice: 0, seed: 1 });
                ir.body.push(Set(Arg(1)));
                CheckedAdd(read)
            }
            Self::CountZero => Set(Add(Box::new(Acc), Box::new(zero))),
            Self::FindZero => {
                ir.result = Len(0);
                ReturnIf(zero, super::Expr::Index)
            }
        };
        ir.body.push(if self == Self::Sum {
            Reverse(0, vec![step])
        } else {
            For(0, vec![step])
        });
        ir
    }
    fn application(self, xs: Expr, seed: u64) -> (Env, Expr) {
        let (env, f, _) = source(self);
        let mut e = f.app(xs.clone());
        if self == Self::CopySlice {
            e = e.app(xs)
        } else if matches!(self, Self::Sum | Self::FillU64 | Self::AddInplace) {
            e = e.app(NatLit(seed).expr())
        }
        (env, e)
    }
    /// Copy uses xs as both input lists. Use transform_words for distinct values.
    /// For short literal inputs. Large Nat iteration is subject to evaluator fuel.
    pub fn literal(self, xs: &[u64], seed: u64) -> Result<Program, cg::Error> {
        let (env, e) = self.application(input(xs), seed);
        cg::erase(&env, &e)
    }
    /// Kernel reduction can skip unused Nat induction hypotheses for huge words.
    /// Return a wider natural so callers can independently check both
    /// overflow and reduction modulo 2^64. Cap unary expansion.
    pub fn reduce(self, xs: &[u64], seed: u64) -> heather_k1::Result<u128> {
        let (env, e) = self.application(input(xs), seed);
        Self::wide(&env, e)
    }
    /// Small input oracle. Project mathematical Nat results to words only
    /// after reduction so a carry out of MAX is observable.
    pub fn transform_words(self, xs: &[u64], scalar: u64, src: &[u64]) -> heather_k1::Result<Vec<u64>> {
        let (env, f, _) = source(self);
        let dst = f.app(input(xs));
        let mut e = match self {
            Self::CopySlice if src.len() == xs.len() => dst.app(input(src)),
            Self::FillU64 | Self::AddInplace => dst.app(NatLit(scalar).expr()),
            Self::ReverseInplace => dst,
            _ => return Err(heather_k1::Error::Mismatch),
        };
        let mut out = vec![];
        loop {
            let term = env.whnf(0, &e, 1000000)?;
            let (head, args) = term.spine();
            match (&**head, args.as_slice()) {
                (Const(1, _), [_]) if out.len() == xs.len() => return Ok(out),
                (Const(2, _), [_, x, tail]) if out.len() < xs.len() => {
                    out.push(Self::wide(&env, x.clone())? as u64);
                    e = tail.clone();
                }
                _ => return Err(heather_k1::Error::Mismatch),
            }
        }
    }
    fn wide(env: &Env, mut e: Expr) -> heather_k1::Result<u128> {
        for n in 0..100_000u128 {
            match &*env.whnf(0, &e, 1000000)? {
                Zero => return Ok(n),
                NatLit(m) => return Ok(n + u128::from(*m)),
                Succ(t) => e = t.clone(),
                _ => return Err(heather_k1::Error::Mismatch),
            }
        }
        Err(heather_k1::Error::Fuel)
    }
    /// Build n-1 ones followed by a zero inside K1, with constant term depth.
    pub fn benchmark(self, n: usize) -> Program {
        assert!(n > 0);
        let xs = ElimNat(
            fun(list()),
            cons(0, nil()),
            fun(lam(list(), cons(1, v(0)))),
            NatLit((n - 1) as u64).expr(),
        )
        .expr();
        let (env, e) = if self == Self::CopySlice {
            let (env, f, _) = source(self);
            let dst = ElimNat(fun(list()), nil(), fun(lam(list(), cons(0, v(0)))),
                NatLit(n as u64).expr()).expr();
            (env, f.apps([dst, xs]))
        } else {
            self.application(xs, u64::from(MUTABLE.contains(&self)))
        };
        cg::erase(&env, &e).unwrap()
    }
    pub fn boxed(self) -> C99Module {
        let (env, f, _) = source(self);
        let (params, result) = cg::infer_c_abi(&env, &f).unwrap();
        cg::emit_c99_module(
            &env,
            &[ExportSpec {
                name: &format!("boxed_{}", self.name()),
                root: &f,
                params: &params,
                result,
                arena: true,
            }],
        )
        .unwrap()
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct CompileCert {
    pub kernel: Kernel,
    pub symbol: String,
    pub params: Vec<AbiType>,
    /// Ordered ownership modes, including the in-place destination at 0
    /// for list-valued sources. Native exports return its length.
    pub loans: Vec<Param>,
    pub source_result: AbiType,
    pub result: AbiType,
    pub declaration_hash: u64,
    pub declaration_wire: Vec<u8>,
    pub erased: Vec<Premise>,
    /// Declaration indices in the replayed prefix.
    pub root: u32,
    pub sum_evidence: Option<SumEvidence>,
    pub object: Vec<u8>,
}
#[derive(Debug, PartialEq, Eq)]
pub struct SumEvidence {
    pub contract: u32,
    pub empty: u32,
    pub step: u32,
    pub suffix_bounds: u32,
    pub decrease: u32,
}
pub const FLAGS: &[&str] = &[
    "-std=c99",
    "-O2",
    "-falign-functions=64",
    "-ffreestanding",
    "-fno-builtin",
    "-Wall",
    "-Wextra",
    "-Werror",
];
impl Kernel {
    /// Rebuild from the fixed export table. No user-provided IR can be
    /// substituted for the reference implementation under the same ID.
    pub fn compile(self) -> Result<(C99Module, CompileCert), String> {
        let (env, f, bytes) = source(self);
        let (params, result) = cg::infer_c_abi(&env, &f).map_err(|e| format!("{e:?}"))?;
        let ir = self.ir();
        let expected = if MUTABLE.contains(&self) { AbiType::U64Slice } else { AbiType::U64 };
        if params != ir.params.iter().map(|p| p.abi()).collect::<Vec<_>>() || result != expected
        {
            return Err("K1 signature mismatch".into());
        }
        let module = ir.emit()?;
        if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            return Err("requires Linux x86-64 System V".into());
        }
        // The assembler needs a seekable output. Keep the file anonymous
        // while GCC opens its inherited descriptor through /dev/stdout.
        let temp = std::env::temp_dir().join(format!(
            "k1-owned-{}-{}.o",
            std::process::id(),
            NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        ));
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let file = std::fs::File::create_new(&temp).map_err(|e| e.to_string())?;
        std::fs::remove_file(&temp).map_err(|e| e.to_string())?;
        let mut child = Command::new("gcc")
            .args(FLAGS)
            .args(["-x", "c", "-c", "-", "-o", "/dev/stdout"])
            .stdin(Stdio::piped())
            .stdout(file.try_clone().map_err(|e| e.to_string())?)
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| e.to_string())?;
        child
            .stdin
            .take()
            .unwrap()
            .write_all(module.implementation.as_bytes())
            .map_err(|e| e.to_string())?;
        let output = child.wait_with_output().map_err(|e| e.to_string())?;
        if !output.status.success() {
            return Err(String::from_utf8_lossy(&output.stderr).into_owned());
        }
        let declaration_hash = bytes.iter().fold(0xcbf29ce484222325u64, |h, b| {
            (h ^ u64::from(*b)).wrapping_mul(0x100000001b3)
        });
        Ok((
            module,
            CompileCert {
                kernel: self,
                root: 4,
                sum_evidence: (self == Self::Sum).then_some(SumEvidence {
                    contract: 9,
                    empty: 7,
                    step: 8,
                    suffix_bounds: 11,
                    decrease: 13,
                }),
                symbol: ir.symbol,
                params,
                loans: ir.params,
                source_result: result,
                result: AbiType::U64,
                declaration_hash,
                declaration_wire: bytes,
                erased: ir.proofs,
                object: {
                    let mut buf = vec![];
                    std::io::Read::read_to_end(&mut &file, &mut buf).map_err(|e| e.to_string())?;
                    buf
                },
            },
        ))
    }
}
impl CompileCert {
    /// Exact reproducibility check, not a machine-code correctness theorem.
    pub fn verify(&self) -> Result<(), String> {
        if self.kernel.compile()?.1 != *self {
            return Err("certificate or object mismatch".into());
        }
        Ok(())
    }
}

// Proof declarations share the same checked prefix as the executable.
fn pi(t: Expr, b: Expr) -> Expr {
    Pi(t, b).expr()
}
fn add(a: Expr, h: Expr) -> Expr {
    ElimNat(fun(Nat.expr()), a, fun(fun(Succ(v(0)).expr())), h).expr()
}
fn sum(xs: Expr, s: Expr) -> Expr {
    c(4).apps([xs, s])
}
fn fits(n: Expr) -> Expr {
    c(5).app(n)
}
fn proof(n: Expr) -> Expr {
    Squash(fits(n)).expr()
}
fn pred_ty() -> Expr {
    pi(Nat.expr(), Sort(L::zero()).expr())
}
// P is the most recent binder.
fn closed() -> Expr {
    pi(Nat.expr(), pi(v(1).app(v(0)), v(2).app(Succ(v(1)).expr())))
}

fn sum_proofs(env: &mut Env, decls: &mut Vec<Decl>) {
    let mut define = |id, ty: Option<Expr>, body: Expr| {
        let ty = ty.unwrap_or_else(|| env.infer(0, &body, 10000000).unwrap());
        let d = Decl::Def {
            univ_params: 0,
            ty,
            body,
            reducible: true,
        };
        assert_eq!(
            env.add(&d, 10000000)
                .unwrap_or_else(|e| panic!("{id}: {e:?}"))
                .start,
            id
        );
        decls.push(d);
    };
    // Church order n <= MAX: every successor-closed predicate true at n
    // holds at MAX. In particular one may instantiate P with (n <= _).
    let fits_body = fun(pi(
        pred_ty(),
        pi(
            closed(),
            pi(v(1).app(v(2)), v(2).app(NatLit(u64::MAX).expr())),
        ),
    ));
    define(5, None, fits_body);
    // acc h erased q:fits(acc+h) P step start:P(acc). Induct on h to get
    // P(acc+h), then q supplies P(MAX).
    let motive = fun(v(3).app(add(v(7), v(0))));
    let advance = fun(lam(
        v(3).app(add(v(7), v(0))),
        v(3).apps([add(v(8), v(1)), v(0)]),
    ));
    let reach = ElimNat(motive, v(0), advance, v(5)).expr();
    let use_bound = v(3).apps([v(2), v(1), reach]);
    let smaller = lam(pred_ty(), lam(closed(), lam(v(1).app(v(5)), use_bound)));
    // Eliminate the erased evidence only into another squash.
    let domain = proof(add(v(1), v(0)));
    let family = lam(proof(add(v(2), v(1))), fits(v(3)));
    let branch = lam(fits(add(v(2), v(1))), MkSquash(fits(v(3)), smaller).expr());
    let descent = fun(fun(lam(domain, ElimSquash(family, branch, v(0)).expr())));
    define(
        6,
        Some(pi(
            Nat.expr(),
            pi(Nat.expr(), pi(proof(add(v(1), v(0))), proof(v(2)))),
        )),
        descent,
    );
    // The two loop equations, checked by conversion against declaration 4.
    let eq = |x, y| Id(Nat.expr(), x, y).expr();
    define(
        7,
        Some(pi(Nat.expr(), eq(sum(nil(), v(0)), v(0)))),
        fun(Refl(Nat.expr(), v(0)).expr()),
    );
    let cons = c(2).apps([Nat.expr(), v(2), v(1)]);
    let rhs = add(sum(v(1), v(0)), v(2));
    let ty = pi(
        Nat.expr(),
        pi(list(), pi(Nat.expr(), eq(sum(cons, v(0)), rhs.clone()))),
    );
    define(
        8,
        Some(ty),
        fun(lam(list(), fun(Refl(Nat.expr(), rhs).expr()))),
    );
    // Explicit contract wrapper; the executable is its proof-independent body.
    define(
        9,
        None,
        lam(list(), fun(lam(proof(sum(v(1), v(0))), sum(v(2), v(1))))),
    );
    // AllFits seed xs pairs the erased bound for xs with AllFits on
    // its tail. The empty case remembers the bound on the seed.
    let list_cons = |h, t| c(2).apps([Nat.expr(), h, t]);
    let rec = |l| Const(3, vec![L::constant(l)]).expr();
    let universe = Sort(L::constant(1)).expr();
    // seed xs head tail ih
    let pair_ty = Sigma(proof(sum(list_cons(v(2), v(1)), v(4))), v(1)).expr();
    let arm = fun(lam(list(), lam(universe.clone(), pair_ty)));
    let all = rec(2).apps([Nat.expr(), lam(list(), universe), proof(v(1)), arm, v(0)]);
    define(10, None, fun(lam(list(), all)));
    let safe = |s, xs| c(10).apps([s, xs]);
    let goal = |xs: Expr, seed: Expr, under_xs, under_seed| {
        pi(proof(sum(xs, seed)), safe(under_seed, under_xs))
    };
    let motive = lam(list(), goal(v(0), v(2), v(1), v(3)));
    let base = lam(proof(v(1)), v(0));
    // seed xs head tail ih bound
    let tail_bound = c(6).apps([sum(v(2), v(5)), v(3), v(0)]);
    let pair = Pair(
        safe(v(5), list_cons(v(3), v(2))),
        v(0),
        v(1).app(tail_bound),
    )
    .expr();
    let step = fun(lam(
        list(),
        lam(
            goal(v(0), v(3), v(1), v(4)),
            lam(proof(sum(list_cons(v(2), v(1)), v(4))), pair),
        ),
    ));
    let induction = rec(1).apps([Nat.expr(), motive, base, step, v(0)]);
    define(
        11,
        Some(pi(Nat.expr(), pi(list(), goal(v(0), v(1), v(1), v(2))))),
        fun(lam(list(), induction)),
    );
    let len = rec(0).apps([
        Nat.expr(),
        lam(list(), Nat.expr()),
        Zero.expr(),
        fun(lam(list(), fun(Succ(v(0)).expr()))),
        v(0),
    ]);
    define(12, None, lam(list(), len));
    let next = Succ(c(12).app(v(0))).expr();
    let decrease = eq(c(12).app(list_cons(v(1), v(0))), next.clone());
    define(
        13,
        Some(pi(Nat.expr(), pi(list(), decrease))),
        fun(lam(list(), Refl(Nat.expr(), next).expr())),
    );
}
