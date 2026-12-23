//! Closed, replayable source definitions for the supported exports.
mod model;
mod templates;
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
    DotProduct,
    AxpyInplace,
    MemcmpU64,
    ClampInplace,
    ScaleInplace,
    SquareInplace,
    ZeroU64,
    CapInplace,
    FloorInplace,
}
pub const MUTABLE: [Kernel; 11] = [
    Kernel::FillU64, Kernel::AddInplace, Kernel::CopySlice, Kernel::ReverseInplace, Kernel::AxpyInplace, Kernel::ClampInplace,
    Kernel::ScaleInplace, Kernel::SquareInplace, Kernel::ZeroU64, Kernel::CapInplace, Kernel::FloorInplace,
];
pub const ALL: [Kernel; 16] = [
    Kernel::Sum, Kernel::CountZero, Kernel::FindZero, Kernel::FillU64,
    Kernel::AddInplace, Kernel::CopySlice, Kernel::ReverseInplace, Kernel::AxpyInplace, Kernel::ClampInplace,
    Kernel::ScaleInplace, Kernel::SquareInplace, Kernel::ZeroU64, Kernel::CapInplace, Kernel::FloorInplace,
    Kernel::DotProduct, Kernel::MemcmpU64,
];
pub const SCALAR: [Kernel; 5] = [Kernel::DotProduct, Kernel::MemcmpU64, Kernel::Sum, Kernel::CountZero, Kernel::FindZero];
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
        Kernel::ZeroU64 | Kernel::SquareInplace => {
            let x = if k == Kernel::ZeroU64 { Zero.expr() } else { product(v(2), v(2)) };
            let step = fun(lam(list(), lam(list(), prepend(x, v(0)))));
            lam(list(), fold.apps([lam(list(), list()), nil(), step, v(0)]))
        }
        Kernel::ScaleInplace | Kernel::CapInplace | Kernel::FloorInplace |
        Kernel::FillU64 | Kernel::AddInplace => {
            // xs, scalar, head, tail, ih. Iterate over the scalar for addition.
            let x = match k {
                Kernel::FillU64 => v(3),
                Kernel::ScaleInplace => product(v(2), v(3)),
                Kernel::CapInplace => choose(compare(v(3), v(2), false), v(3), v(2)),
                Kernel::FloorInplace => choose(compare(v(3), v(2), false), v(2), v(3)),
                _ => add(v(2), v(3)),
            };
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
// Compare by consuming one successor from each operand. At zero on
// the left, <= succeeds unconditionally and equality tests the right.
fn compare(a: Expr, b: Expr, equality: bool) -> Expr {
    let one = NatLit(1).expr();
    let z = Zero.expr();
    let base = if equality {
        ElimNat(fun(Nat.expr()), one, fun(fun(z.clone())), v(0)).expr()
    } else { one };
    let ty = pi(Nat.expr(), Nat.expr());
    // predecessor, recursive comparison, rhs, predecessor(rhs), ignored
    let arm = ElimNat(fun(Nat.expr()), z, fun(fun(v(3).app(v(1)))), v(0)).expr();
    ElimNat(fun(ty.clone()), fun(base), fun(lam(ty, fun(arm))), a).expr().app(b)
}
fn choose(test: Expr, yes: Expr, no: Expr) -> Expr {
    // Bind both alternatives outside the Nat step.
    fun(fun(fun(ElimNat(fun(Nat.expr()), v(0), fun(fun(v(3))), v(2)).expr())))
        .apps([test, yes, no])
}
fn clamp() -> Expr {
    // xs lo hi head tail ih
    let lower = choose(compare(v(4), v(2), false), v(2), v(4));
    let word = choose(compare(v(3), lower.clone(), false), v(3), lower);
    let step = fun(lam(list(), lam(list(), c(2).apps([Nat.expr(), word, v(0)]))));
    let fold = Const(3, vec![L::zero()]).expr().apps([
        Nat.expr(), lam(list(), list()), nil(), step, v(2),
    ]);
    lam(list(), fun(fun(fold)))
}
fn product(x: Expr, y: Expr) -> Expr {
    let step = fun(fun(add(v(3), v(0))));
    fun(fun(ElimNat(fun(Nat.expr()), Zero.expr(), step, v(0)).expr())).apps([x, y])
}
// Fold xs to a function on ys. Two inner eliminators destructure
// ys. Their nil case for a nonempty xs is unreachable under SameLength.
fn zip(k: Kernel) -> Expr {
    let axpy = k == Kernel::AxpyInplace;
    let result = if axpy { list() } else { Nat.expr() };
    let empty = if axpy { nil() } else { Zero.expr() };
    let ty = pi(list(), result.clone());
    let fold = Const(3, vec![L::zero()]).expr().app(Nat.expr());
    // [a] xs ys x xt ih remaining_ys. Project head and tail separately
    // so strict evaluation never calls ih inside a fold over remaining_ys.
    let head = fold.clone().apps([
        lam(list(), Nat.expr()), Zero.expr(), fun(lam(list(), fun(v(2)))), v(0),
    ]);
    let tail = fold.clone().apps([
        lam(list(), list()), nil(), fun(lam(list(), lam(list(), v(1)))), v(0),
    ]);
    let rest = v(1).app(tail);
    let body = match k {
        Kernel::DotProduct => add(product(v(3), head), rest),
        Kernel::MemcmpU64 => choose(compare(v(3), head, true), Succ(rest).expr(), Zero.expr()),
        Kernel::AxpyInplace => {
            let word = add(head, product(v(6), v(3)));
            c(2).apps([Nat.expr(), word, rest])
        }
        _ => unreachable!(),
    };
    let step = fun(lam(list(), lam(ty.clone(), lam(list(), body))));
    let outer = fold.apps([lam(list(), ty), lam(list(), empty), step, v(1), v(0)]);
    let pair = lam(list(), lam(list(), outer));
    if axpy { fun(pair) } else { pair }
}

fn source(k: Kernel) -> (Env, Expr, Vec<u8>) {
    let ctor = |fields| CtorDecl {
        fields,
        result_indices: vec![],
    };
    let data = Decl::IndBlock(IndBlock {
        eta: false,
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
    let body = match k {
        Kernel::ClampInplace => clamp(),
        Kernel::DotProduct | Kernel::MemcmpU64 | Kernel::AxpyInplace => zip(k),
        _ if MUTABLE.contains(&k) => transform(k),
        _ => scalar(k),
    };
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
    if matches!(k, Kernel::DotProduct | Kernel::MemcmpU64 | Kernel::AxpyInplace) {
        // Bind the erased premise in a checked contract wrapper. Declaration
        // 4 remains the proof-independent executable used for ABI inference.
        let length = lam(list(), Const(3, vec![L::zero()]).expr().apps([
            Nat.expr(), lam(list(), Nat.expr()), Zero.expr(),
            fun(lam(list(), fun(Succ(v(0)).expr()))), v(0),
        ]));
        let equal = Id(Nat.expr(), c(5).app(v(1)), c(5).app(v(0))).expr();
        let axpy = k == Kernel::AxpyInplace;
        let root = if axpy { c(id).app(v(3)) } else { c(id) };
        let contract = lam(list(), lam(list(),
            lam(Squash(equal).expr(), root.apps([v(2), v(1)]))));
        for body in [length, if axpy { fun(contract) } else { contract }] {
            let def = Decl::Def {
                univ_params: 0,
                ty: env.infer(0, &body, 1000000).unwrap(),
                body,
                reducible: true,
            };
            env.add(&def, 1000000).unwrap();
            decls.push(def);
        }
    }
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
            Self::DotProduct => "dot_product",
            Self::AxpyInplace => "axpy_inplace",
            Self::MemcmpU64 => "memcmp_u64",
            Self::ClampInplace => "clamp_inplace",
            Self::ScaleInplace => "scale_inplace",
            Self::SquareInplace => "square_inplace",
            Self::ZeroU64 => "zero_u64",
            Self::CapInplace => "cap_inplace",
            Self::FloorInplace => "floor_inplace",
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
        let bx = Box::new;
        let step = match self {
            Self::DotProduct | Self::MemcmpU64 => {
                ir.params.push(Param::Shared);
                ir.proofs.push(Premise::SameLength(0, 1));
                let rhs = Read(1, Index::Loop, Some(Witness::Proof(0)));
                if self == Self::DotProduct {
                    Set(Add(bx(Acc), bx(Mul(bx(read), bx(rhs)))))
                } else {
                    ir.result = Len(0);
                    ReturnIf(Eq(bx(Eq(bx(read), bx(rhs))), bx(Lit(0))), super::Expr::Index)
                }
            }
            Self::AxpyInplace => {
                ir.params = vec![Param::Word, Param::Shared, Param::Exclusive];
                ir.proofs.push(Premise::SameLength(1, 2));
                let y = Some(Witness::Proof(0));
                let product = Mul(bx(Arg(0)), bx(Read(1, Index::Loop, bound)));
                let value = Add(bx(product), bx(Read(2, Index::Loop, y)));
                ir.body.push(For(1, vec![Write(2, Index::Loop, y, value)]));
                ir.result = Len(2);
                return ir;
            }
            Self::ClampInplace => {
                ir.params.extend([Param::Word, Param::Word]);
                let lower = Select(bx(Lt(bx(read.clone()), bx(Arg(1)))), bx(Arg(1)), bx(read));
                ir.body.push(For(0, vec![Set(lower),
                    write(Select(bx(Lt(bx(Arg(2)), bx(Acc))), bx(Arg(2)), bx(Acc)))]));
                return ir;
            }
            Self::ZeroU64 => write(Lit(0)),
            Self::SquareInplace => write(Mul(bx(read.clone()), bx(read))),
            Self::ScaleInplace | Self::CapInplace | Self::FloorInplace => {
                ir.params.push(Param::Word);
                let lt = Lt(bx(read.clone()), bx(Arg(1)));
                write(match self {
                    Self::ScaleInplace => Mul(bx(read), bx(Arg(1))),
                    Self::CapInplace => Select(bx(lt), bx(read), bx(Arg(1))),
                    _ => Select(bx(lt), bx(Arg(1)), bx(read)),
                })
            }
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
        let word = NatLit(seed).expr();
        match self {
            Self::AxpyInplace => return (env, f.apps([word, xs.clone(), xs])),
            Self::ClampInplace => return (env, f.apps([xs, word, NatLit(2).expr()])),
            Self::DotProduct | Self::MemcmpU64 => return (env, f.apps([xs.clone(), xs])),
            _ => {}
        }
        let mut e = f.app(xs.clone());
        if self == Self::CopySlice {
            e = e.app(xs)
        } else if matches!(self, Self::Sum | Self::FillU64 | Self::AddInplace | Self::ScaleInplace | Self::CapInplace | Self::FloorInplace) {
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
    /// The first argument is the original destination. For AXPY pass
    /// (y, a, x), for clamp pass (x, lo, &[hi]).
    /// Small input oracle. Project mathematical Nat results to words only
    /// after reduction so a carry out of MAX is observable.
    pub fn transform_words(self, xs: &[u64], scalar: u64, src: &[u64]) -> heather_k1::Result<Vec<u64>> {
        let (env, f, _) = source(self);
        let dst = f.app(input(xs));
        let e = match self {
            Self::AxpyInplace if src.len() == xs.len() =>
                f.apps([NatLit(scalar).expr(), input(src), input(xs)]),
            Self::ClampInplace if src.len() == 1 =>
                dst.apps([NatLit(scalar).expr(), NatLit(src[0]).expr()]),
            Self::CopySlice if src.len() == xs.len() => dst.app(input(src)),
            Self::ScaleInplace | Self::CapInplace | Self::FloorInplace |
            Self::FillU64 | Self::AddInplace => dst.app(NatLit(scalar).expr()),
            Self::SquareInplace | Self::ZeroU64 | Self::ReverseInplace => dst,
            _ => return Err(heather_k1::Error::Mismatch),
        };
        Self::words(&env, e, xs.len())
    }
    pub fn reduce_pair(self, xs: &[u64], ys: &[u64]) -> heather_k1::Result<u64> {
        if xs.len() != ys.len() || !matches!(self, Self::DotProduct | Self::MemcmpU64) {
            return Err(heather_k1::Error::Mismatch);
        }
        let (env, f, _) = source(self);
        Ok(Self::wide(&env, f.apps([input(xs), input(ys)]))? as u64)
    }
    fn words(env: &Env, mut e: Expr, len: usize) -> heather_k1::Result<Vec<u64>> {
        let mut out = vec![];
        loop {
            let term = env.whnf(0, &e, 1000000)?;
            let (head, args) = term.spine();
            match (&**head, args.as_slice()) {
                (Const(1, _), [_]) if out.len() == len => return Ok(out),
                (Const(2, _), [_, x, tail]) if out.len() < len => {
                    out.push(Self::wide(env, x.clone())? as u64);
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
    /// Ordered ownership modes, including the exclusive destination
    /// for list-valued sources. Native exports return its length.
    pub loans: Vec<Param>,
    pub source_result: AbiType,
    pub result: AbiType,
    pub declaration_hash: String,
    pub c_sha256: String,
    pub object_sha256: String,
    pub implementation: String,
    pub undefined_symbols: Vec<u8>,
    pub declaration_wire: Vec<u8>,
    pub erased: Vec<Premise>,
    /// Declaration indices in the replayed prefix.
    pub root: u32,
    pub sum_evidence: Option<SumEvidence>,
    pub object: Vec<u8>,
    pub text: Vec<u8>,
    pub text_sha256: String,
    pub theorem: Option<usize>,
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
    "-fno-unroll-loops",
    "-falign-functions=64",
    "-ffreestanding",
    "-fno-builtin",
    // Ubuntu's GCC marks each function with `endbr64` unless told not to.
    "-fcf-protection=none",
    "-Wall",
    "-Wextra",
    "-Werror",
];
impl Kernel {
    /// Rebuild from the fixed export table. No user-provided IR can be
    /// substituted for the reference implementation under the same ID.
    pub fn compile(self) -> Result<(C99Module, CompileCert), String> {
        let result = self.rebuild()?;
        replay(&result.1.declaration_wire)?;
        Ok(result)
    }

    /// Regenerate the canonical record for a verifier that will replay the
    /// supplied wire separately. Book checks declarations during construction.
    pub fn rebuild(self) -> Result<(C99Module, CompileCert), String> {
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
        use std::os::fd::AsRawFd;
        let symbols = Command::new("nm").arg("-u")
            .arg(format!("/proc/{}/fd/{}", std::process::id(), file.as_raw_fd()))
            .output().map_err(|e| e.to_string())?;
        if !symbols.status.success() || !symbols.stdout.is_empty() || !symbols.stderr.is_empty() {
            return Err(format!("nm -u failed or found undefined symbols: {symbols:?}"));
        }
        let hot = Command::new("objcopy").args(["-O", "binary", "-j", ".text"])
            .arg(format!("/proc/{}/fd/{}", std::process::id(), file.as_raw_fd()))
            .arg("/dev/stdout").output().map_err(|e| e.to_string())?;
        if !hot.status.success() || hot.stdout.is_empty() || !hot.stderr.is_empty() {
            return Err(format!("cannot extract .text: {hot:?}"));
        }
        let text = hot.stdout;
        let (bytes, theorem) = model::prove(self, &bytes, &text)?;
        let mut object = vec![];
        std::io::Read::read_to_end(&mut &file, &mut object).map_err(|e| e.to_string())?;
        let implementation = module.implementation.clone();
        Ok((
            module,
            CompileCert {
                kernel: self,
                text_sha256: sha256(&text)?,
                text,
                theorem,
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
                declaration_hash: sha256(&bytes)?,
                c_sha256: sha256(implementation.as_bytes())?,
                object_sha256: sha256(&object)?,
                undefined_symbols: symbols.stdout,
                declaration_wire: bytes,
                erased: ir.proofs,
                implementation,
                object,
            },
        ))
    }
}
fn sha256(bytes: &[u8]) -> Result<String, String> {
    let mut child = Command::new("sha256sum")
        .stdin(Stdio::piped()).stdout(Stdio::piped())
        .spawn().map_err(|e| e.to_string())?;
    let sent = child.stdin.take().unwrap().write_all(bytes);
    let output = child.wait_with_output().map_err(|e| e.to_string())?;
    sent.map_err(|e| e.to_string())?;
    let digest = output.stdout.split(|b| *b == b' ').next().unwrap_or_default();
    if !output.status.success() || digest.len() != 64 || !digest.iter().all(u8::is_ascii_hexdigit) {
        return Err("invalid sha256sum output".into());
    }
    String::from_utf8(digest.to_vec()).map_err(|e| e.to_string())
}

/// Verify external artifacts as well as the embedded record and regenerated ABI.
pub fn verify_cert(cert: &CompileCert, c: &[u8], object: &[u8]) -> Result<(), String> {
    if c != cert.implementation.as_bytes() || object != cert.object {
        return Err("emitted C or object mismatch".into());
    }
    cert.verify()
}
fn replay(bytes: &[u8]) -> Result<(), String> {
    let decls = wire::decode(bytes).map_err(|e| format!("wire: {e:?}"))?;
    if decls.iter().any(|d| matches!(d, Decl::Axiom { .. })) {
        return Err("axiom in certificate".into());
    }
    wire::replay(bytes, wire::Limits::default()).map_err(|e| format!("replay: {e:?}"))?;
    Ok(())
}

impl CompileCert {
    /// Compare to this record and replay. Use a freshly compiled record
    /// as the authority, or call verify first on an untrusted record.
    pub fn replay_wire(&self, bytes: &[u8]) -> Result<(), String> {
        self.check_wire_identity(bytes)?;
        replay(bytes)
    }

    /// Pin the theorem and entire prefix before selecting a replay backend.
    /// This comparison alone does not check the proof.
    pub fn check_wire_identity(&self, bytes: &[u8]) -> Result<(), String> {
        if bytes != self.declaration_wire {
            return Err("proof mismatch".into());
        }
        Ok(())
    }

    /// Declared DAG size in the v2 wire header. Only meaningful after replay.
    pub fn nodes(&self) -> u32 {
        self.declaration_wire.get(4..8).and_then(|b| b.try_into().ok())
            .map_or(0, u32::from_le_bytes)
    }

    /// Regenerate the checked prefix and require exact artifact identity.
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
