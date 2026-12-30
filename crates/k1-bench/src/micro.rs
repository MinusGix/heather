//! Pure-Rust subsystem microbenchmarks (zero stdlib startup).
//!
//! Each benchmark measures both asymptotic scaling (`slope`) and constant-factor
//! cost (`us_per_unit`, `bytes_per_unit`, `throughput_mb_s`) across growing sizes,
//! stopping cleanly once a size exceeds `limit_ns`.
use heather_k1::{Decl, Env, Expr, LevelExpr, Node, wire};
use heather_k1_omega::{NatPrelude, prove, prove_large};
use k1_arena::{
    Arena, ExprId, Tag,
    check::{CtorDecl, Decl as ArenaDecl, FieldDecl, IndBlock, IndDecl},
};
use std::time::Instant;

/// One measured point in a microbenchmark series.
#[derive(Clone, Debug)]
pub struct MicroPoint {
    pub n: usize,
    pub best_ns: u64,
    pub steps: u64,
    pub bytes: usize,
}

/// Complete scaling and cost-per-unit result for one subsystem microbenchmark.
#[derive(Clone, Debug)]
pub struct MicroSeries {
    pub name: &'static str,
    pub bucket: &'static str,
    pub unit: &'static str,
    pub expected_max_slope: f64,
    pub budget_us_per_unit: f64,
    pub budget_bytes_per_unit: Option<f64>,
    pub points: Vec<MicroPoint>,
    pub stopped: Option<(usize, String)>,
}

impl MicroSeries {
    /// Log-log slope over the last up-to-three non-trivial points (`>= 10 us`).
    pub fn slope(&self) -> Option<f64> {
        let rows: Vec<_> = self
            .points
            .iter()
            .filter(|p| p.best_ns >= 10_000)
            .collect();
        let rows = if rows.len() >= 3 { &rows[rows.len() - 3..] } else { &rows[..] };
        if rows.len() < 2 {
            return None;
        }
        let (a, b) = (rows[0], rows[rows.len() - 1]);
        if a.n == 0 || b.n <= a.n || a.best_ns == 0 || b.best_ns == 0 {
            return None;
        }
        Some((b.best_ns as f64 / a.best_ns as f64).ln() / (b.n as f64 / a.n as f64).ln())
    }

    pub fn us_per_unit(&self) -> Option<f64> {
        let p = self.points.last()?;
        (p.n > 0).then_some((p.best_ns as f64 / 1_000.0) / p.n as f64)
    }

    pub fn bytes_per_unit(&self) -> Option<f64> {
        let p = self.points.last()?;
        (p.n > 0 && p.bytes > 0).then_some(p.bytes as f64 / p.n as f64)
    }

    pub fn throughput_mb_s(&self) -> Option<f64> {
        let p = self.points.last()?;
        (p.bytes > 0 && p.best_ns > 0)
            .then_some((p.bytes as f64 / (1024.0 * 1024.0)) / (p.best_ns as f64 / 1e9))
    }

    pub fn flags(&self) -> Vec<&'static str> {
        let mut out = Vec::new();
        if self.stopped.is_some() {
            out.push("CLIFF");
        }
        if let Some(s) = self.slope() {
            if s >= 3.5 {
                out.push("EXP");
            } else if s >= 1.8 && s > self.expected_max_slope {
                out.push("QUAD");
            } else if s > self.expected_max_slope {
                out.push("SUPERLIN");
            }
        }
        if let Some(u) = self.us_per_unit()
            && u > self.budget_us_per_unit
        {
            out.push("HIGH_US");
        }
        if let (Some(b), Some(cap)) = (self.bytes_per_unit(), self.budget_bytes_per_unit)
            && b > cap
        {
            out.push("HIGH_B");
        }
        if out.is_empty() {
            out.push("OK");
        }
        out
    }
}

struct MicroSpec {
    name: &'static str,
    bucket: &'static str,
    unit: &'static str,
    sizes: &'static [usize],
    expected_max_slope: f64,
    budget_us_per_unit: f64,
    budget_bytes_per_unit: Option<f64>,
    run: fn(usize, u64) -> Result<MicroPoint, String>,
}

const SPECS: &[MicroSpec] = &[
    MicroSpec {
        name: "micro/k1-arena decode+check",
        bucket: "kernel",
        unit: "decl",
        sizes: &[100, 200, 400, 800, 1600],
        expected_max_slope: 1.25,
        budget_us_per_unit: 20.0,
        budget_bytes_per_unit: Some(256.0),
        run: bench_arena_decode_check,
    },
    MicroSpec {
        name: "micro/k1-arena fact transfer",
        bucket: "kernel",
        unit: "decl",
        sizes: &[100, 200, 400, 800, 1600],
        expected_max_slope: 1.25,
        budget_us_per_unit: 5.0,
        budget_bytes_per_unit: None,
        run: bench_arena_fact_transfer,
    },
    MicroSpec {
        name: "micro/k1-arena closed Nat add",
        bucket: "kernel",
        unit: "val",
        sizes: &[64, 256, 1024, 4096, 16384],
        expected_max_slope: 0.35,
        budget_us_per_unit: 0.05,
        budget_bytes_per_unit: None,
        run: bench_arena_closed_nat_add,
    },
    MicroSpec {
        name: "micro/k1-arena unary ElimNat",
        bucket: "kernel",
        unit: "step",
        sizes: &[64, 256, 1024, 4096],
        expected_max_slope: 1.25,
        budget_us_per_unit: 0.25,
        budget_bytes_per_unit: None,
        run: bench_arena_unary_elim_nat,
    },
    MicroSpec {
        name: "micro/k1-arena List::rec spine",
        bucket: "kernel",
        unit: "elem",
        sizes: &[16, 32, 64, 128, 256],
        expected_max_slope: 1.25,
        budget_us_per_unit: 5.0,
        budget_bytes_per_unit: None,
        run: bench_arena_list_rec_spine,
    },
    MicroSpec {
        name: "micro/k1-arena import+export",
        bucket: "boundary",
        unit: "node",
        sizes: &[100, 200, 400, 800, 1600],
        expected_max_slope: 1.25,
        budget_us_per_unit: 0.5,
        budget_bytes_per_unit: None,
        run: bench_arena_import_export,
    },
    MicroSpec {
        name: "micro/k1-omega shared DAG",
        bucket: "omega",
        unit: "depth",
        sizes: &[4, 8, 16, 32, 64],
        expected_max_slope: 1.35,
        budget_us_per_unit: 100.0,
        budget_bytes_per_unit: Some(2048.0),
        run: bench_omega_shared_dag,
    },
    MicroSpec {
        name: "micro/k1-omega linear chain",
        bucket: "omega",
        unit: "bound",
        sizes: &[8, 16, 32, 64],
        expected_max_slope: 2.25,
        budget_us_per_unit: 200.0,
        budget_bytes_per_unit: Some(2048.0),
        run: bench_omega_linear_chain,
    },
    MicroSpec {
        name: "micro/wire encode+remap+decode",
        bucket: "wire",
        unit: "decl",
        sizes: &[100, 200, 400, 800, 1600],
        expected_max_slope: 1.25,
        budget_us_per_unit: 10.0,
        budget_bytes_per_unit: Some(256.0),
        run: bench_wire_roundtrip,
    },
];

/// Run all subsystem microbenchmarks matching `only` with a per-size time cap.
pub fn run_all(only: &str, limit_ns: u64) -> Vec<MicroSeries> {
    let mut out = Vec::new();
    for spec in SPECS.iter().filter(|s| s.name.contains(only)) {
        let mut points = Vec::new();
        let mut stopped = None;
        for &n in spec.sizes {
            match (spec.run)(n, limit_ns) {
                Ok(p) => {
                    let over = p.best_ns > limit_ns;
                    points.push(p);
                    if over {
                        break;
                    }
                }
                Err(why) => {
                    stopped = Some((n, why));
                    break;
                }
            }
        }
        out.push(MicroSeries {
            name: spec.name,
            bucket: spec.bucket,
            unit: spec.unit,
            expected_max_slope: spec.expected_max_slope,
            budget_us_per_unit: spec.budget_us_per_unit,
            budget_bytes_per_unit: spec.budget_bytes_per_unit,
            points,
            stopped,
        });
    }
    out
}

/// Time `f`, keeping the fastest run out of at least 3 runs (or up to ~10 ms / 2*limit).
fn timed<T>(limit_ns: u64, mut f: impl FnMut() -> Result<T, String>) -> Result<(u64, T), String> {
    let wall = Instant::now();
    let mut best = u64::MAX;
    let mut last = None;
    for run in 0..16u32 {
        let t0 = Instant::now();
        let val = f()?;
        let dt = t0.elapsed().as_nanos() as u64;
        best = best.min(dt);
        last = Some(val);
        if (run >= 2 && wall.elapsed().as_millis() >= 8)
            || wall.elapsed().as_nanos() as u64 >= limit_ns.saturating_mul(2).max(1_000_000)
        {
            break;
        }
    }
    Ok((best, last.unwrap()))
}

fn chain_decls(n: usize) -> Vec<Decl> {
    let nat = Node::Nat.expr();
    let ty = Node::Pi(nat.clone(), nat.clone()).expr();
    let v0 = Node::Var(0).expr();
    let mut decls = Vec::with_capacity(n);
    for i in 0..n {
        let body_inner = if i == 0 {
            Node::Succ(v0.clone()).expr()
        } else {
            Node::App(
                Node::Const((i - 1) as u32, vec![]).expr(),
                Node::Succ(v0.clone()).expr(),
            )
            .expr()
        };
        decls.push(Decl::Def {
            univ_params: 0,
            ty: ty.clone(),
            body: Node::Lam(nat.clone(), body_inner).expr(),
            reducible: true,
        });
    }
    decls
}

fn bench_arena_decode_check(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let decls = chain_decls(n);
    let bytes = wire::encode(&decls).map_err(|e| format!("{e:?}"))?;
    let limits = wire::Limits {
        nodes: 2_000_000,
        elements: 2_000_000,
        offsets: 1_000_000,
        declarations: 100_000,
        fuel: u64::MAX,
    };
    let (best_ns, (count, _)) = timed(limit_ns, || {
        k1_arena::replay(&bytes, limits).map_err(|e| format!("{e:?}"))
    })?;
    if count != n {
        return Err(format!("expected {n} declarations, got {count}"));
    }
    Ok(MicroPoint { n, best_ns, steps: 0, bytes: bytes.len() })
}

fn add_chain_to_arena(arena: &mut Arena, n: usize) -> Result<(), String> {
    let nat = arena.make(Tag::Nat, &[]).map_err(|e| format!("{e:?}"))?;
    let ty = arena.make(Tag::Pi, &[nat, nat]).map_err(|e| format!("{e:?}"))?;
    let v0 = arena.var(0).map_err(|e| format!("{e:?}"))?;
    let succ_v0 = arena.make(Tag::Succ, &[v0]).map_err(|e| format!("{e:?}"))?;
    for i in 0..n {
        let inner = if i == 0 {
            succ_v0
        } else {
            let prev = arena.constant((i - 1) as u32, &[]).map_err(|e| format!("{e:?}"))?;
            arena.make(Tag::App, &[prev, succ_v0]).map_err(|e| format!("{e:?}"))?
        };
        let body = arena.make(Tag::Lam, &[nat, inner]).map_err(|e| format!("{e:?}"))?;
        arena
            .add(0, ArenaDecl::Def(ty, body), u64::MAX)
            .map_err(|e| format!("{e:?}"))?;
    }
    Ok(())
}

fn bench_arena_fact_transfer(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    // Warm the process-wide Facts table once in a donor arena.
    let mut donor = Arena::new(true);
    add_chain_to_arena(&mut donor, n)?;
    // Measure transferring the exact same declarations into a fresh arena via Facts.
    let (best_ns, steps) = timed(limit_ns, || {
        let mut target = Arena::new(true);
        add_chain_to_arena(&mut target, n)?;
        Ok(target.steps)
    })?;
    Ok(MicroPoint { n, best_ns, steps, bytes: 0 })
}

/// Build `add: Nat -> Nat -> Nat` via `ElimNat` in `arena` (recognized by `fast.rs`).
fn install_add(arena: &mut Arena) -> Result<u32, String> {
    let nat = arena.make(Tag::Nat, &[]).map_err(|e| format!("{e:?}"))?;
    let nat_to_nat = arena.make(Tag::Pi, &[nat, nat]).map_err(|e| format!("{e:?}"))?;
    let ty = arena.make(Tag::Pi, &[nat, nat_to_nat]).map_err(|e| format!("{e:?}"))?;
    let v0 = arena.var(0).map_err(|e| format!("{e:?}"))?;
    let v1 = arena.var(1).map_err(|e| format!("{e:?}"))?;
    let motive = arena.make(Tag::Lam, &[nat, nat]).map_err(|e| format!("{e:?}"))?;
    let succ_ih = arena.make(Tag::Succ, &[v0]).map_err(|e| format!("{e:?}"))?;
    let step_inner = arena.make(Tag::Lam, &[nat, succ_ih]).map_err(|e| format!("{e:?}"))?;
    let step = arena.make(Tag::Lam, &[nat, step_inner]).map_err(|e| format!("{e:?}"))?;
    let elim = arena
        .make(Tag::ElimNat, &[motive, v0, step, v1])
        .map_err(|e| format!("{e:?}"))?;
    let body_b = arena.make(Tag::Lam, &[nat, elim]).map_err(|e| format!("{e:?}"))?;
    let body = arena.make(Tag::Lam, &[nat, body_b]).map_err(|e| format!("{e:?}"))?;
    arena
        .add(0, ArenaDecl::Def(ty, body), u64::MAX)
        .map_err(|e| format!("{e:?}"))
}

fn bench_arena_closed_nat_add(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let mut arena = Arena::new(true);
    let add_id = install_add(&mut arena)?;
    let add_c = arena.constant(add_id, &[]).map_err(|e| format!("{e:?}"))?;
    let k = arena.literal(n as u64).map_err(|e| format!("{e:?}"))?;
    let two_k = arena.literal((2 * n) as u64).map_err(|e| format!("{e:?}"))?;
    let add_k = arena.make(Tag::App, &[add_c, k]).map_err(|e| format!("{e:?}"))?;
    let lhs = arena.make(Tag::App, &[add_k, k]).map_err(|e| format!("{e:?}"))?;
    let (best_ns, steps) = timed(limit_ns, || {
        let before = arena.steps;
        let ok = arena.def_eq(0, lhs, two_k, 10_000_000).map_err(|e| format!("{e:?}"))?;
        if !ok {
            return Err("closed Nat add def_eq returned false".into());
        }
        Ok(arena.steps - before)
    })?;
    Ok(MicroPoint { n, best_ns, steps, bytes: 0 })
}

fn bench_arena_unary_elim_nat(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let mut arena = Arena::new(true);
    let nat = arena.make(Tag::Nat, &[]).map_err(|e| format!("{e:?}"))?;
    let ty = arena.make(Tag::Pi, &[nat, nat]).map_err(|e| format!("{e:?}"))?;
    let zero = arena.make(Tag::Zero, &[]).map_err(|e| format!("{e:?}"))?;
    let v0 = arena.var(0).map_err(|e| format!("{e:?}"))?;
    let motive = arena.make(Tag::Lam, &[nat, nat]).map_err(|e| format!("{e:?}"))?;
    let s1 = arena.make(Tag::Succ, &[v0]).map_err(|e| format!("{e:?}"))?;
    let s2 = arena.make(Tag::Succ, &[s1]).map_err(|e| format!("{e:?}"))?;
    let step_inner = arena.make(Tag::Lam, &[nat, s2]).map_err(|e| format!("{e:?}"))?;
    let step = arena.make(Tag::Lam, &[nat, step_inner]).map_err(|e| format!("{e:?}"))?;
    let elim = arena
        .make(Tag::ElimNat, &[motive, zero, step, v0])
        .map_err(|e| format!("{e:?}"))?;
    let body = arena.make(Tag::Lam, &[nat, elim]).map_err(|e| format!("{e:?}"))?;
    let twice_id = arena
        .add(0, ArenaDecl::Def(ty, body), u64::MAX)
        .map_err(|e| format!("{e:?}"))?;
    let twice_c = arena.constant(twice_id, &[]).map_err(|e| format!("{e:?}"))?;
    let k = arena.literal(n as u64).map_err(|e| format!("{e:?}"))?;
    let two_k = arena.literal((2 * n) as u64).map_err(|e| format!("{e:?}"))?;
    let lhs = arena.make(Tag::App, &[twice_c, k]).map_err(|e| format!("{e:?}"))?;
    let (best_ns, steps) = timed(limit_ns, || {
        let before = arena.steps;
        let ok = arena.def_eq(0, lhs, two_k, 10_000_000).map_err(|e| format!("{e:?}"))?;
        if !ok {
            return Err("unary twice def_eq returned false".into());
        }
        Ok(arena.steps - before)
    })?;
    Ok(MicroPoint { n, best_ns, steps, bytes: 0 })
}

fn bench_arena_list_rec_spine(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let mut arena = Arena::new(true);
    let add_id = install_add(&mut arena)?;
    let nat = arena.make(Tag::Nat, &[]).map_err(|e| format!("{e:?}"))?;
    let zero = arena.make(Tag::Zero, &[]).map_err(|e| format!("{e:?}"))?;
    let l0 = arena.intern_level(&LevelExpr::zero()).map_err(|e| format!("{e:?}"))?;

    // Inductive NatList { Nil, Cons(hd: Nat, tl: NatList) }
    let block = IndBlock {
        eta: false,
        univ_params: 0,
        params: vec![],
        members: vec![IndDecl {
            indices: vec![],
            sort: LevelExpr::zero(),
            ctors: vec![
                CtorDecl { fields: vec![], result_indices: vec![] },
                CtorDecl {
                    fields: vec![
                        FieldDecl::Plain(nat),
                        FieldDecl::Rec { member: 0, tele: vec![], indices: vec![] },
                    ],
                    result_indices: vec![],
                },
            ],
        }],
    };
    let slots = arena.add_ind(&block, u64::MAX).map_err(|e| format!("{e:?}"))?;
    let list_id = slots.start;
    let cons_id = slots.start + 2;
    let rec_id = slots.start + 3;

    let list_ty = arena.constant(list_id, &[]).map_err(|e| format!("{e:?}"))?;
    let cons_c = arena.constant(cons_id, &[]).map_err(|e| format!("{e:?}"))?;
    let rec_c = arena.constant(rec_id, &[l0]).map_err(|e| format!("{e:?}"))?;
    let v0 = arena.var(0).map_err(|e| format!("{e:?}"))?;

    // len(xs) = rec (λ _. Nat) 0 (λ _hd _tl ih. Succ(ih)) xs
    let motive = arena.make(Tag::Lam, &[list_ty, nat]).map_err(|e| format!("{e:?}"))?;
    let succ_ih = arena.make(Tag::Succ, &[v0]).map_err(|e| format!("{e:?}"))?;
    let m_ih = arena.make(Tag::Lam, &[nat, succ_ih]).map_err(|e| format!("{e:?}"))?;
    let m_tl = arena.make(Tag::Lam, &[list_ty, m_ih]).map_err(|e| format!("{e:?}"))?;
    let m_hd = arena.make(Tag::Lam, &[nat, m_tl]).map_err(|e| format!("{e:?}"))?;
    let r1 = arena.make(Tag::App, &[rec_c, motive]).map_err(|e| format!("{e:?}"))?;
    let r2 = arena.make(Tag::App, &[r1, zero]).map_err(|e| format!("{e:?}"))?;
    let r3 = arena.make(Tag::App, &[r2, m_hd]).map_err(|e| format!("{e:?}"))?;
    let r4 = arena.make(Tag::App, &[r3, v0]).map_err(|e| format!("{e:?}"))?;
    let len_ty = arena.make(Tag::Pi, &[list_ty, nat]).map_err(|e| format!("{e:?}"))?;
    let len_body = arena.make(Tag::Lam, &[list_ty, r4]).map_err(|e| format!("{e:?}"))?;
    let len_id = arena
        .add(0, ArenaDecl::Def(len_ty, len_body), u64::MAX)
        .map_err(|e| format!("{e:?}"))?;
    let len_c = arena.constant(len_id, &[]).map_err(|e| format!("{e:?}"))?;
    let add_c = arena.constant(add_id, &[]).map_err(|e| format!("{e:?}"))?;

    // Compare `λ xs. len (Cons 0 (Cons 0 ... xs))` with `λ xs. add n (len xs)`.
    let mut spine: ExprId = v0;
    for _ in 0..n {
        let c0 = arena.make(Tag::App, &[cons_c, zero]).map_err(|e| format!("{e:?}"))?;
        spine = arena.make(Tag::App, &[c0, spine]).map_err(|e| format!("{e:?}"))?;
    }
    let lhs_body = arena.make(Tag::App, &[len_c, spine]).map_err(|e| format!("{e:?}"))?;
    let lhs = arena.make(Tag::Lam, &[list_ty, lhs_body]).map_err(|e| format!("{e:?}"))?;

    let k = arena.literal(n as u64).map_err(|e| format!("{e:?}"))?;
    let len_x = arena.make(Tag::App, &[len_c, v0]).map_err(|e| format!("{e:?}"))?;
    let add_k = arena.make(Tag::App, &[add_c, k]).map_err(|e| format!("{e:?}"))?;
    let rhs_body = arena.make(Tag::App, &[add_k, len_x]).map_err(|e| format!("{e:?}"))?;
    let rhs = arena.make(Tag::Lam, &[list_ty, rhs_body]).map_err(|e| format!("{e:?}"))?;

    let (best_ns, steps) = timed(limit_ns, || {
        let before = arena.steps;
        let ok = arena.def_eq(0, lhs, rhs, 10_000_000).map_err(|e| format!("{e:?}"))?;
        if !ok {
            return Err("List::rec neutral spine def_eq returned false".into());
        }
        Ok(arena.steps - before)
    })?;
    Ok(MicroPoint { n, best_ns, steps, bytes: 0 })
}

fn bench_arena_import_export(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    // Shared DAG of `n` nodes with `2^n` tree paths: `t_{i+1} = Pair(Nat, t_i, t_i)`.
    let nat = Node::Nat.expr();
    let mut cur = Node::Zero.expr();
    for _ in 0..n {
        cur = Node::Pair(nat.clone(), cur.clone(), cur).expr();
    }
    let (best_ns, ()) = timed(limit_ns, || {
        let mut arena = Arena::new(true);
        let id = arena.import(&cur).map_err(|e| format!("{e:?}"))?;
        let _back = arena.export(id).map_err(|e| format!("{e:?}"))?;
        Ok(())
    })?;
    Ok(MicroPoint { n, best_ns, steps: 0, bytes: 0 })
}

fn bench_omega_shared_dag(depth: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let mut env = Env::default();
    let laws = NatPrelude::install(&mut env).map_err(|e| format!("{e:?}"))?;
    let add = Node::Const(laws.add, vec![]).expr();
    let le = Node::Const(laws.le, vec![]).expr();
    let mut cur: Expr = Node::Var(0).expr();
    for _ in 0..depth {
        cur = add.clone().apps([cur.clone(), cur]);
    }
    let ctx = [Node::Nat.expr()];
    let goal = le.apps([cur.clone(), cur]);
    let (best_ns, decl) = timed(limit_ns, || {
        prove_large(&laws, &ctx, &goal, 10_000_000).map_err(|e| format!("{e:?}"))
    })?;
    let bytes = wire::encode(&[decl]).map_err(|e| format!("{e:?}"))?.len();
    Ok(MicroPoint { n: depth, best_ns, steps: 0, bytes })
}

fn bench_omega_linear_chain(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let mut env = Env::default();
    let laws = NatPrelude::install(&mut env).map_err(|e| format!("{e:?}"))?;
    let le = Node::Const(laws.le, vec![]).expr();
    // Context: x0..x_n: Nat, then h0: x0 <= x1, ..., h_{n-1}: x_{n-1} <= x_n.
    let mut ctx: Vec<Expr> = vec![Node::Nat.expr(); n + 1];
    for i in 0..n {
        let len = ctx.len();
        let xi = Node::Var((len - 1 - i) as u32).expr();
        let xnext = Node::Var((len - 1 - (i + 1)) as u32).expr();
        ctx.push(le.clone().apps([xi, xnext]));
    }
    let total = ctx.len();
    let x0 = Node::Var((total - 1) as u32).expr();
    let xn = Node::Var((total - 1 - n) as u32).expr();
    let goal = le.apps([x0, xn]);
    let (best_ns, decl) = timed(limit_ns, || {
        prove(&laws, &ctx, &goal, 10_000_000).map_err(|e| format!("{e:?}"))
    })?;
    let bytes = wire::encode(&[decl]).map_err(|e| format!("{e:?}"))?.len();
    Ok(MicroPoint { n, best_ns, steps: 0, bytes })
}

fn bench_wire_roundtrip(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let decls = chain_decls(n);
    let limits = wire::Limits {
        nodes: 2_000_000,
        elements: 2_000_000,
        offsets: 1_000_000,
        declarations: 100_000,
        fuel: u64::MAX,
    };
    let (best_ns, bytes) = timed(limit_ns, || {
        let encoded = wire::encode_remapped(&decls, &mut Ok).map_err(|e| format!("{e:?}"))?;
        let decoded = wire::decode_within(&encoded, limits).map_err(|e| format!("{e:?}"))?;
        if decoded.len() != n {
            return Err(format!("decoded {} != {n}", decoded.len()));
        }
        Ok(encoded.len())
    })?;
    Ok(MicroPoint { n, best_ns, steps: 0, bytes })
}
