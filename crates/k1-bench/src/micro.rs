//! Pure-Rust subsystem microbenchmarks (zero stdlib startup).
//!
//! Each benchmark measures both asymptotic scaling (`slope`) and constant-factor
//! cost (`us_per_unit`, `bytes_per_unit`, `throughput_mb_s`) across growing sizes,
//! stopping cleanly once a size exceeds `limit_ns`.
use heather_k1::{Decl, Draft, Env, Expr, LevelExpr, Node, wire};
use heather_k1_omega::{NatPrelude, prove, prove_large};
use heather_k1_store::{Decl as StoreDecl, Segment, encode_with_refs};
use heather_k1_tactics::{RwStep, Simp};
use heather_syntax_v2::parse_file;
use k1_arena::{
    Arena, ExprId, Tag, WireV2Encoder,
    check::{CtorDecl, Decl as ArenaDecl, FieldDecl, IndBlock, IndDecl},
    remap_wire_v2_slots,
};
use std::{fmt::Write, time::Instant};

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
    MicroSpec {
        name: "micro/syntax-v2 parse",
        bucket: "parse",
        unit: "decl",
        sizes: &[50, 100, 200, 400, 800],
        expected_max_slope: 1.25,
        budget_us_per_unit: 15.0,
        budget_bytes_per_unit: None,
        run: bench_syntax_parse,
    },
    MicroSpec {
        name: "micro/k1-arena check large proof",
        bucket: "kernel",
        unit: "step",
        sizes: &[16, 32, 64, 128, 256],
        expected_max_slope: 1.35,
        budget_us_per_unit: 20.0,
        budget_bytes_per_unit: None,
        run: bench_arena_check_large_proof,
    },
    MicroSpec {
        name: "micro/k1-arena def_eq open DAG",
        bucket: "kernel",
        unit: "depth",
        sizes: &[4, 8, 16, 32, 64],
        expected_max_slope: 1.35,
        budget_us_per_unit: 20.0,
        budget_bytes_per_unit: None,
        run: bench_arena_def_eq_open_dag,
    },
    MicroSpec {
        name: "micro/k1-arena def_eq delta chain",
        bucket: "kernel",
        unit: "def",
        sizes: &[16, 32, 64, 128, 256],
        expected_max_slope: 1.35,
        budget_us_per_unit: 10.0,
        budget_bytes_per_unit: None,
        run: bench_arena_def_eq_delta_chain,
    },
    MicroSpec {
        name: "micro/k1-arena struct proj+eta",
        bucket: "kernel",
        unit: "field",
        sizes: &[4, 8, 16, 32, 64],
        expected_max_slope: 1.5,
        budget_us_per_unit: 50.0,
        budget_bytes_per_unit: None,
        run: bench_arena_struct_proj_eta,
    },
    MicroSpec {
        name: "micro/k1-arena Arena::copy",
        bucket: "kernel",
        unit: "decl",
        sizes: &[100, 200, 400, 800, 1600],
        expected_max_slope: 1.25,
        budget_us_per_unit: 1.0,
        budget_bytes_per_unit: None,
        run: bench_arena_copy,
    },
    MicroSpec {
        name: "micro/k1-arena checkpoint+rewind",
        bucket: "kernel",
        unit: "decl",
        sizes: &[100, 200, 400, 800, 1600],
        expected_max_slope: 0.35,
        budget_us_per_unit: 0.5,
        budget_bytes_per_unit: None,
        run: bench_arena_checkpoint_rewind,
    },
    MicroSpec {
        name: "micro/k1-arena checked export+import",
        bucket: "boundary",
        unit: "decl",
        sizes: &[100, 200, 400, 800, 1600],
        expected_max_slope: 1.25,
        budget_us_per_unit: 5.0,
        budget_bytes_per_unit: None,
        run: bench_arena_checked_transfer,
    },
    MicroSpec {
        name: "micro/k1-arena wire_v2 encode+remap",
        bucket: "wire",
        unit: "decl",
        sizes: &[100, 200, 400, 800, 1600],
        expected_max_slope: 1.25,
        budget_us_per_unit: 5.0,
        budget_bytes_per_unit: Some(256.0),
        run: bench_wire_v2_encode_remap,
    },
    MicroSpec {
        name: "micro/k1-store segment encode+open",
        bucket: "store",
        unit: "decl",
        sizes: &[100, 200, 400, 800, 1600],
        expected_max_slope: 1.25,
        budget_us_per_unit: 5.0,
        budget_bytes_per_unit: Some(512.0),
        run: bench_store_segment,
    },
    MicroSpec {
        name: "micro/k1-tactics Simp rw chain",
        bucket: "tactics",
        unit: "step",
        sizes: &[4, 8, 16, 32, 64],
        expected_max_slope: 1.5,
        budget_us_per_unit: 100.0,
        budget_bytes_per_unit: None,
        run: bench_tactics_simp_rw,
    },
    MicroSpec {
        name: "micro/k1-tactics Simp grind paths",
        bucket: "tactics",
        unit: "eq",
        sizes: &[4, 8, 12, 16, 24],
        expected_max_slope: 1.5,
        budget_us_per_unit: 150.0,
        budget_bytes_per_unit: None,
        run: bench_tactics_simp_grind,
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

fn bench_syntax_parse(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let mut src = String::with_capacity(n * 160);
    for i in 0..n {
        if i % 4 == 0 {
            writeln!(src, "struct Rec{i} {{ a: Nat, b: Nat, ok: a == a }}").unwrap();
        } else if i % 4 == 1 {
            writeln!(
                src,
                "fn f{i}(x, y: Nat) → Nat {{ if x == 0 {{ y }} else {{ Succ(y) }} }}"
            )
            .unwrap();
        } else if i % 4 == 2 {
            writeln!(
                src,
                "theorem t{i}(a, b: Nat, h: a == b): Succ(a) == Succ(b) {{ rw(h); Refl() }}"
            )
            .unwrap();
        } else {
            writeln!(
                src,
                "fn m{i}(x: Nat) → Nat {{ match x {{ Zero => 0, Succ(k) => Succ(k) }} }}"
            )
            .unwrap();
        }
    }
    let (best_ns, decl_count) = timed(limit_ns, || {
        let ast = parse_file(&src);
        if let Some(e) = ast.errors.first() {
            return Err(e.describe(&src));
        }
        Ok(ast.decls.len())
    })?;
    if decl_count != n {
        return Err(format!("parsed {decl_count} decls != {n}"));
    }
    Ok(MicroPoint { n, best_ns, steps: 0, bytes: src.len() })
}

fn bench_arena_check_large_proof(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    // Build `axiom a: Nat -> Nat`, then time checking a theorem with `n` chained
    // equalities `h_i: a i == a (i+1)` proved via `n - 1` nested `J` transitivity steps.
    let mut arena = Arena::new(false);
    let nat = arena.make(Tag::Nat, &[]).map_err(|e| format!("{e:?}"))?;
    let nat_fn = arena.make(Tag::Pi, &[nat, nat]).map_err(|e| format!("{e:?}"))?;
    let a_id = arena
        .add(0, ArenaDecl::Axiom(nat_fn), u64::MAX)
        .map_err(|e| format!("{e:?}"))?;
    let a_c = arena.constant(a_id, &[]).map_err(|e| format!("{e:?}"))?;

    let mut a_k = Vec::with_capacity(n + 1);
    for i in 0..=n {
        let k = arena.literal(i as u64).map_err(|e| format!("{e:?}"))?;
        a_k.push(arena.make(Tag::App, &[a_c, k]).map_err(|e| format!("{e:?}"))?);
    }

    // Theorem type: (h0: a 0 == a 1) -> ... -> (h_{n-1}: a (n-1) == a n) -> a 0 == a n
    let mut ty = arena
        .make(Tag::Id, &[nat, a_k[0], a_k[n]])
        .map_err(|e| format!("{e:?}"))?;
    for i in (0..n).rev() {
        let h_ty = arena
            .make(Tag::Id, &[nat, a_k[i], a_k[i + 1]])
            .map_err(|e| format!("{e:?}"))?;
        ty = arena.make(Tag::Pi, &[h_ty, ty]).map_err(|e| format!("{e:?}"))?;
    }

    // Proof body under n binders: h_i is Var((n - 1 - i) as u32).
    // Chain trans(a_0, a_i, a_{i+1}, acc, h_i) using J.
    let v0 = arena.var(0).map_err(|e| format!("{e:?}"))?;
    let v1 = arena.var(1).map_err(|e| format!("{e:?}"))?;
    let mut proof = arena.var((n - 1) as u32).map_err(|e| format!("{e:?}"))?;
    for i in 1..n {
        // motive = λ y: Nat. λ _p: Id Nat a_i y. Id Nat a_0 y
        let eq_i_y = arena
            .make(Tag::Id, &[nat, a_k[i], v0])
            .map_err(|e| format!("{e:?}"))?;
        let eq_0_y = arena
            .make(Tag::Id, &[nat, a_k[0], v1])
            .map_err(|e| format!("{e:?}"))?;
        let m_inner = arena.make(Tag::Lam, &[eq_i_y, eq_0_y]).map_err(|e| format!("{e:?}"))?;
        let motive = arena.make(Tag::Lam, &[nat, m_inner]).map_err(|e| format!("{e:?}"))?;
        let h_i = arena.var((n - 1 - i) as u32).map_err(|e| format!("{e:?}"))?;
        proof = arena
            .make(Tag::J, &[motive, proof, h_i])
            .map_err(|e| format!("{e:?}"))?;
    }
    for i in (0..n).rev() {
        let h_ty = arena
            .make(Tag::Id, &[nat, a_k[i], a_k[i + 1]])
            .map_err(|e| format!("{e:?}"))?;
        proof = arena.make(Tag::Lam, &[h_ty, proof]).map_err(|e| format!("{e:?}"))?;
    }

    let (best_ns, steps) = timed(limit_ns, || {
        let mut run_arena = arena.copy();
        let before = run_arena.steps;
        run_arena
            .add(0, ArenaDecl::Def(ty, proof), 10_000_000)
            .map_err(|e| format!("{e:?}"))?;
        Ok(run_arena.steps - before)
    })?;
    Ok(MicroPoint { n, best_ns, steps, bytes: 0 })
}

fn bench_arena_def_eq_open_dag(depth: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    // Two distinct-ID open DAGs of depth `depth` (`2^depth` tree paths):
    //   LHS = λ x: Nat. pair(...pair(x, x)...)
    //   RHS = λ x: Nat. pair(...pair(id(x), id(x))...)
    // Pointer equality never fires until the leaf reduces `id(x) -> x`.
    let mut arena = Arena::new(true);
    let nat = arena.make(Tag::Nat, &[]).map_err(|e| format!("{e:?}"))?;
    let nat_fn = arena.make(Tag::Pi, &[nat, nat]).map_err(|e| format!("{e:?}"))?;
    let nat2_fn = arena.make(Tag::Pi, &[nat, nat_fn]).map_err(|e| format!("{e:?}"))?;
    let pair_id = arena
        .add(0, ArenaDecl::Axiom(nat2_fn), u64::MAX)
        .map_err(|e| format!("{e:?}"))?;
    let v0 = arena.var(0).map_err(|e| format!("{e:?}"))?;
    let id_body = arena.make(Tag::Lam, &[nat, v0]).map_err(|e| format!("{e:?}"))?;
    let id_id = arena
        .add(0, ArenaDecl::Def(nat_fn, id_body), u64::MAX)
        .map_err(|e| format!("{e:?}"))?;
    let pair_c = arena.constant(pair_id, &[]).map_err(|e| format!("{e:?}"))?;
    let id_c = arena.constant(id_id, &[]).map_err(|e| format!("{e:?}"))?;

    let mut lhs = v0;
    let mut rhs = arena.make(Tag::App, &[id_c, v0]).map_err(|e| format!("{e:?}"))?;
    for _ in 0..depth {
        let lp = arena.make(Tag::App, &[pair_c, lhs]).map_err(|e| format!("{e:?}"))?;
        lhs = arena.make(Tag::App, &[lp, lhs]).map_err(|e| format!("{e:?}"))?;
        let rp = arena.make(Tag::App, &[pair_c, rhs]).map_err(|e| format!("{e:?}"))?;
        rhs = arena.make(Tag::App, &[rp, rhs]).map_err(|e| format!("{e:?}"))?;
    }
    let lhs = arena.make(Tag::Lam, &[nat, lhs]).map_err(|e| format!("{e:?}"))?;
    let rhs = arena.make(Tag::Lam, &[nat, rhs]).map_err(|e| format!("{e:?}"))?;

    let (best_ns, steps) = timed(limit_ns, || {
        let before = arena.steps;
        let ok = arena.def_eq(0, lhs, rhs, 10_000_000).map_err(|e| format!("{e:?}"))?;
        if !ok {
            return Err("open DAG def_eq returned false".into());
        }
        Ok(arena.steps - before)
    })?;
    Ok(MicroPoint { n: depth, best_ns, steps, bytes: 0 })
}

fn bench_arena_def_eq_delta_chain(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let mut arena = Arena::new(true);
    add_chain_to_arena(&mut arena, n)?;
    let nat = arena.make(Tag::Nat, &[]).map_err(|e| format!("{e:?}"))?;
    let v0 = arena.var(0).map_err(|e| format!("{e:?}"))?;
    let last_c = arena.constant((n - 1) as u32, &[]).map_err(|e| format!("{e:?}"))?;
    let lhs_body = arena.make(Tag::App, &[last_c, v0]).map_err(|e| format!("{e:?}"))?;
    let lhs = arena.make(Tag::Lam, &[nat, lhs_body]).map_err(|e| format!("{e:?}"))?;
    let mut rhs_body = v0;
    for _ in 0..n {
        rhs_body = arena.make(Tag::Succ, &[rhs_body]).map_err(|e| format!("{e:?}"))?;
    }
    let rhs = arena.make(Tag::Lam, &[nat, rhs_body]).map_err(|e| format!("{e:?}"))?;
    let (best_ns, steps) = timed(limit_ns, || {
        let before = arena.steps;
        let ok = arena.def_eq(0, lhs, rhs, 10_000_000).map_err(|e| format!("{e:?}"))?;
        if !ok {
            return Err("delta chain def_eq returned false".into());
        }
        Ok(arena.steps - before)
    })?;
    Ok(MicroPoint { n, best_ns, steps, bytes: 0 })
}

fn bench_arena_struct_proj_eta(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let mut arena = Arena::new(true);
    let nat = arena.make(Tag::Nat, &[]).map_err(|e| format!("{e:?}"))?;
    let fields = vec![FieldDecl::Plain(nat); n];
    let block = IndBlock {
        eta: true,
        univ_params: 0,
        params: vec![],
        members: vec![IndDecl {
            indices: vec![],
            sort: LevelExpr::zero(),
            ctors: vec![CtorDecl { fields, result_indices: vec![] }],
        }],
    };
    let slots = arena.add_ind(&block, u64::MAX).map_err(|e| format!("{e:?}"))?;
    let s_id = slots.start;
    let mk_id = slots.start + 1;
    let first_proj = slots.start + 2;
    let s_ty = arena.constant(s_id, &[]).map_err(|e| format!("{e:?}"))?;
    let mk_c = arena.constant(mk_id, &[]).map_err(|e| format!("{e:?}"))?;
    let v0 = arena.var(0).map_err(|e| format!("{e:?}"))?;

    // Compare `λ s: S. S::mk(p0 s, ..., p_{n-1} s)` with `λ s: S. s` via built-in eta + projections.
    let mut reconstructed = mk_c;
    for i in 0..n as u32 {
        let pc = arena.constant(first_proj + i, &[]).map_err(|e| format!("{e:?}"))?;
        let pv = arena.make(Tag::App, &[pc, v0]).map_err(|e| format!("{e:?}"))?;
        reconstructed = arena.make(Tag::App, &[reconstructed, pv]).map_err(|e| format!("{e:?}"))?;
    }
    let lhs = arena.make(Tag::Lam, &[s_ty, reconstructed]).map_err(|e| format!("{e:?}"))?;
    let rhs = arena.make(Tag::Lam, &[s_ty, v0]).map_err(|e| format!("{e:?}"))?;
    let (best_ns, steps) = timed(limit_ns, || {
        let before = arena.steps;
        let ok = arena.def_eq(0, lhs, rhs, 10_000_000).map_err(|e| format!("{e:?}"))?;
        if !ok {
            return Err("struct eta def_eq returned false".into());
        }
        Ok(arena.steps - before)
    })?;
    Ok(MicroPoint { n, best_ns, steps, bytes: 0 })
}

fn bench_arena_copy(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let mut arena = Arena::new(true);
    add_chain_to_arena(&mut arena, n)?;
    let (best_ns, copied_len) = timed(limit_ns, || {
        let copy = arena.copy();
        Ok(copy.len())
    })?;
    if copied_len != n {
        return Err(format!("copied len {copied_len} != {n}"));
    }
    Ok(MicroPoint { n, best_ns, steps: 0, bytes: 0 })
}

fn bench_arena_checkpoint_rewind(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let mut arena = Arena::new(true);
    add_chain_to_arena(&mut arena, n)?;
    let zero = arena.make(Tag::Zero, &[]).map_err(|e| format!("{e:?}"))?;
    let last_c = arena.constant((n - 1) as u32, &[]).map_err(|e| format!("{e:?}"))?;
    let (best_ns, ()) = timed(limit_ns, || {
        let cp = arena.checkpoint();
        let mut cur = zero;
        for _ in 0..8 {
            cur = arena.make(Tag::Succ, &[cur]).map_err(|e| format!("{e:?}"))?;
        }
        let _app = arena.make(Tag::App, &[last_c, cur]).map_err(|e| format!("{e:?}"))?;
        arena.rewind(cp).map_err(|e| format!("{e:?}"))?;
        Ok(())
    })?;
    Ok(MicroPoint { n, best_ns, steps: 0, bytes: 0 })
}

fn bench_arena_checked_transfer(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let mut donor = Arena::new(true);
    add_chain_to_arena(&mut donor, n)?;
    let mut captured = Vec::with_capacity(n);
    for id in 0..n as u32 {
        let item = donor
            .capture_checked_term(id)
            .ok_or_else(|| format!("capture_checked_term({id}) returned None"))?;
        captured.push(item);
    }
    let (best_ns, imported) = timed(limit_ns, || {
        let mut target = Arena::new(true);
        for (entry, deps) in &captured {
            let got = target
                .import_verified_term(entry, deps, u64::MAX)
                .map_err(|e| format!("{e:?}"))?;
            if got.is_none() {
                return Err("import_verified_term fell back".into());
            }
        }
        Ok(target.len())
    })?;
    if imported != n {
        return Err(format!("imported {imported} != {n}"));
    }
    Ok(MicroPoint { n, best_ns, steps: 0, bytes: 0 })
}

fn bench_wire_v2_encode_remap(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let mut arena = Arena::new(true);
    let nat = arena.make(Tag::Nat, &[]).map_err(|e| format!("{e:?}"))?;
    let ty = arena.make(Tag::Pi, &[nat, nat]).map_err(|e| format!("{e:?}"))?;
    let v0 = arena.var(0).map_err(|e| format!("{e:?}"))?;
    let succ_v0 = arena.make(Tag::Succ, &[v0]).map_err(|e| format!("{e:?}"))?;
    let mut bodies = Vec::with_capacity(n);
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
        bodies.push(body);
    }

    let (best_ns, total_bytes) = timed(limit_ns, || {
        let mut enc = WireV2Encoder::new();
        let mut sig = Vec::new();
        let mut bytes = 0usize;
        for &body in &bodies {
            sig.clear();
            let mut def = enc
                .encode_def_and_sig(&arena, 0, ty, body, true, true, &mut Ok, &mut sig)
                .map_err(|e| format!("{e:?}"))?;
            remap_wire_v2_slots(&mut def, &mut |id| Ok(id + 1))
                .map_err(|e| format!("{e:?}"))?;
            bytes += sig.len() + def.len();
        }
        Ok(bytes)
    })?;
    Ok(MicroPoint { n, best_ns, steps: 0, bytes: total_bytes })
}

fn bench_store_segment(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let mut arena = Arena::new(true);
    let nat = arena.make(Tag::Nat, &[]).map_err(|e| format!("{e:?}"))?;
    let ty = arena.make(Tag::Pi, &[nat, nat]).map_err(|e| format!("{e:?}"))?;
    let v0 = arena.var(0).map_err(|e| format!("{e:?}"))?;
    let succ_v0 = arena.make(Tag::Succ, &[v0]).map_err(|e| format!("{e:?}"))?;
    let mut enc = WireV2Encoder::new();
    let mut payloads: Vec<(Vec<u8>, Vec<u8>)> = Vec::with_capacity(n);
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
        let mut sig = Vec::new();
        let def = enc
            .encode_def_and_sig(&arena, 0, ty, body, true, true, &mut Ok, &mut sig)
            .map_err(|e| format!("{e:?}"))?;
        payloads.push((sig, def));
    }
    let store_decls: Vec<StoreDecl<'_>> = payloads
        .iter()
        .map(|(sig, def)| StoreDecl { kind: 1, flags: 0, interface: sig, body: def })
        .collect();

    let (best_ns, seg_bytes) = timed(limit_ns, || {
        let (buf, refs) = encode_with_refs(&store_decls).map_err(|e| format!("{e:?}"))?;
        if refs.len() != n {
            return Err(format!("refs {} != {n}", refs.len()));
        }
        let seg = Segment::open(&buf).map_err(|e| format!("{e:?}"))?;
        let mut seen = 0usize;
        for i in 0..seg.len() {
            let e = seg.get(i).ok_or_else(|| format!("missing entry {i}"))?;
            seen += e.interface().map_err(|e| format!("{e:?}"))?.len();
            seen += e.body().map_err(|e| format!("{e:?}"))?.len();
        }
        if seen == 0 {
            return Err("empty segment".into());
        }
        Ok(buf.len())
    })?;
    Ok(MicroPoint { n, best_ns, steps: 0, bytes: seg_bytes })
}

fn bench_tactics_simp_rw(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let mut draft = Draft::default();
    let nat = Node::Nat.expr();
    let nat_fn = Node::Pi(nat.clone(), nat.clone()).expr();
    draft
        .assume(0, Decl::Axiom { univ_params: 0, ty: nat_fn })
        .map_err(|e| format!("{e:?}"))?;
    let a = Node::Const(0, vec![]).expr();
    let a_k = |k: usize| a.clone().app(Node::NatLit(k as u64).expr());

    let mut ctx = Vec::with_capacity(n);
    for i in 0..n {
        ctx.push(Node::Id(nat.clone(), a_k(i), a_k(i + 1)).expr());
    }
    let steps: Vec<RwStep> = (0..n)
        .map(|i| RwStep {
            proof: Node::Var((n - 1 - i) as u32).expr(),
            reverse: false,
            occ: None,
        })
        .collect();
    let goal = Node::Id(nat, a_k(0), a_k(n)).expr();

    let (best_ns, ()) = timed(limit_ns, || {
        let simp = Simp::in_context(&draft, 0, &ctx);
        let _proof = simp.rw(&goal, &steps).map_err(|e| format!("{e:?}"))?;
        Ok(())
    })?;
    Ok(MicroPoint { n, best_ns, steps: 0, bytes: 0 })
}

fn bench_tactics_simp_grind(n: usize, limit_ns: u64) -> Result<MicroPoint, String> {
    let mut draft = Draft::default();
    let nat = Node::Nat.expr();
    let nat_fn = Node::Pi(nat.clone(), nat.clone()).expr();
    draft
        .assume(0, Decl::Axiom { univ_params: 0, ty: nat_fn })
        .map_err(|e| format!("{e:?}"))?;
    let f = Node::Const(0, vec![]).expr();

    // Context: a_0..a_n: Nat, then h_0: a_0 == a_1, ..., h_{n-1}: a_{n-1} == a_n.
    let mut ctx: Vec<Expr> = vec![nat.clone(); n + 1];
    for i in 0..n {
        let len = ctx.len();
        let ai = Node::Var((len - 1 - i) as u32).expr();
        let anext = Node::Var((len - 1 - (i + 1)) as u32).expr();
        ctx.push(Node::Id(nat.clone(), ai, anext).expr());
    }
    let total = ctx.len();
    let a0 = Node::Var((total - 1) as u32).expr();
    let an = Node::Var((total - 1 - n) as u32).expr();
    let facts: Vec<Expr> = (0..n).map(|i| Node::Var((n - 1 - i) as u32).expr()).collect();
    let goal = Node::Id(nat, f.clone().app(a0), f.app(an)).expr();

    let (best_ns, ()) = timed(limit_ns, || {
        let mut simp = Simp::in_context(&draft, 0, &ctx);
        let _proof = simp.grind(&goal, &facts, &[]).map_err(|e| format!("{e:?}"))?;
        Ok(())
    })?;
    Ok(MicroPoint { n, best_ns, steps: 0, bytes: 0 })
}
