//! Fast end-to-end scaling, cost-per-unit, and multi-module phase benchmarks.
//!
//! Uses `heather-k1-modules`'s `Opened::extend` backed by the shared library
//! cache (`target/k1-cache` by default) so stdlib-importing benchmarks start
//! in a fraction of a second, skips small-kernel replay, and enforces a strict
//! per-size time cap (`limit_ns`) so pathological cliffs are flagged cleanly
//! without stalling the iteration loop.
use heather_elab_v2_arena::Module;
use heather_k1::wire;
use heather_k1_modules::{Build, Caches, Opened, build_files, files, open_files};
use heather_syntax_v2::parse_file;
use heather_trace as trace;
use std::{
    collections::BTreeSet,
    fmt::Write,
    fs,
    path::{Path, PathBuf},
    time::Instant,
};

const LIB_ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib");
const DEFAULT_CACHE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../target/k1-cache");

fn join(n: usize, sep: &str, f: impl Fn(usize) -> String) -> String {
    (0..n).map(f).collect::<Vec<_>>().join(sep)
}

/// Phase timings (in nanoseconds) separated from a traced run.
#[derive(Clone, Copy, Debug, Default)]
pub struct Phases {
    pub parse: u64,
    pub plan_imports: u64,
    pub load_imports: u64,
    pub index_imports: u64,
    pub compare_imports: u64,
    pub kernel_imports: u64,
    pub elaborate: u64,
    pub tactic: u64,
    pub copy_tactics: u64,
    pub export: u64,
    pub kernel_decls: u64,
    pub write_cache: u64,
    pub other: u64,
}

impl Phases {
    pub fn import_total(&self) -> u64 {
        self.plan_imports
            + self.load_imports
            + self.index_imports
            + self.compare_imports
            + self.kernel_imports
    }

    /// Non-import, non-cache work that scales with the benchmark body.
    pub fn work_total(&self) -> u64 {
        self.parse
            + self.elaborate
            + self.tactic
            + self.copy_tactics
            + self.export
            + self.kernel_decls
            + self.other
    }

    pub fn cpu_total(&self) -> u64 {
        self.import_total() + self.work_total() + self.write_cache
    }

    pub fn min_with(&mut self, o: &Self) {
        self.parse = self.parse.min(o.parse);
        self.plan_imports = self.plan_imports.min(o.plan_imports);
        self.load_imports = self.load_imports.min(o.load_imports);
        self.index_imports = self.index_imports.min(o.index_imports);
        self.compare_imports = self.compare_imports.min(o.compare_imports);
        self.kernel_imports = self.kernel_imports.min(o.kernel_imports);
        self.elaborate = self.elaborate.min(o.elaborate);
        self.tactic = self.tactic.min(o.tactic);
        self.copy_tactics = self.copy_tactics.min(o.copy_tactics);
        self.export = self.export.min(o.export);
        self.kernel_decls = self.kernel_decls.min(o.kernel_decls);
        self.write_cache = self.write_cache.min(o.write_cache);
        self.other = self.other.min(o.other);
    }

    pub fn top_work_phase(&self) -> (&'static str, f64) {
        let total = self.work_total().max(1) as f64;
        let parts = [
            ("parse", self.parse),
            ("elab", self.elaborate + self.other),
            ("tactic", self.tactic),
            ("copy", self.copy_tactics),
            ("export", self.export),
            ("kernel", self.kernel_decls),
        ];
        let (name, ns) = parts.into_iter().max_by_key(|&(_, t)| t).unwrap_or(("other", 0));
        (name, 100.0 * ns as f64 / total)
    }

    fn from_jobs(jobs: &[trace::Job]) -> (Self, u64, u64) {
        let mut p = Self::default();
        let (mut elab_steps, mut kernel_steps) = (0u64, 0u64);
        for job in jobs {
            for d in &job.declarations {
                elab_steps += d.steps.0;
                kernel_steps += d.steps.1;
            }
            for ph in &job.phases {
                if ph.name.starts_with("wait") || (job.kind == "main" && ph.name == "build") {
                    continue;
                }
                match (ph.name, ph.detail.as_str()) {
                    ("parse", _) => p.parse += ph.own,
                    ("plan imports", _) => p.plan_imports += ph.own,
                    ("load imports" | "load imports later", _) => p.load_imports += ph.own,
                    ("index imports", _) => p.index_imports += ph.own,
                    ("compare imports", _) => p.compare_imports += ph.own,
                    (trace::KERNEL, "imports") => p.kernel_imports += ph.own,
                    (trace::KERNEL, _) => p.kernel_decls += ph.own,
                    ("elaborate", _) => p.elaborate += ph.own,
                    ("elab", "lift") => p.export += ph.own,
                    ("elab", _) => p.elaborate += ph.own,
                    ("tactic", _) => p.tactic += ph.own,
                    ("copy for tactics", _) => p.copy_tactics += ph.own,
                    ("export", _) => p.export += ph.own,
                    ("write cache" | "write receipts" | "write registry" | "write", _) => {
                        p.write_cache += ph.own
                    }
                    ("read cache" | "read receipts", _) => {}
                    _ => p.other += ph.own,
                }
            }
        }
        (p, elab_steps, kernel_steps)
    }
}

#[derive(Clone, Debug)]
pub struct ScalePoint {
    pub n: usize,
    pub work_ns: u64,
    pub import_ns: u64,
    pub phases: Phases,
    pub elab_steps: u64,
    pub kernel_steps: u64,
    pub source_bytes: usize,
    pub out_bytes: usize,
}

#[derive(Clone, Debug)]
pub struct ScaleSeries {
    pub name: &'static str,
    pub bucket: &'static str,
    pub unit: &'static str,
    pub expected_max_slope: f64,
    pub budget_us_per_unit: f64,
    pub budget_bytes_per_unit: Option<f64>,
    pub points: Vec<ScalePoint>,
    pub stopped: Option<(usize, String)>,
}

impl ScaleSeries {
    /// Local asymptotic log-log slope over the last two non-trivial points (`>= 100 us`),
    /// avoiding dilution by fixed per-call overhead at small sizes.
    pub fn slope(&self) -> Option<f64> {
        let rows: Vec<_> = self.points.iter().filter(|p| p.work_ns >= 100_000).collect();
        if rows.len() < 2 {
            return None;
        }
        let (a, b) = (rows[rows.len() - 2], rows[rows.len() - 1]);
        if a.n == 0 || b.n <= a.n || a.work_ns == 0 || b.work_ns == 0 {
            return None;
        }
        Some((b.work_ns as f64 / a.work_ns as f64).ln() / (b.n as f64 / a.n as f64).ln())
    }

    pub fn us_per_unit(&self) -> Option<f64> {
        let p = self.points.last()?;
        (p.n > 0).then_some((p.work_ns as f64 / 1_000.0) / p.n as f64)
    }

    pub fn steps_per_unit(&self) -> Option<f64> {
        let p = self.points.last()?;
        (p.n > 0).then(|| (p.elab_steps + p.kernel_steps) as f64 / p.n as f64)
    }

    pub fn bytes_per_unit(&self) -> Option<f64> {
        let p = self.points.last()?;
        (p.n > 0 && p.out_bytes > 0).then_some(p.out_bytes as f64 / p.n as f64)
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

pub struct ScaleCase {
    pub name: &'static str,
    pub bucket: &'static str,
    pub unit: &'static str,
    pub imports: &'static [&'static str],
    pub sizes: &'static [usize],
    pub expected_max_slope: f64,
    pub budget_us_per_unit: f64,
    pub budget_bytes_per_unit: Option<f64>,
    pub source: fn(usize) -> String,
}

pub const SCALE_CASES: &[ScaleCase] = &[
    // --- Bucket A: DAG sharing & let-chains ---
    ScaleCase {
        name: "dag/omega let-chain",
        bucket: "dag",
        unit: "let",
        imports: &["std::word"],
        sizes: &[2, 4, 6, 8, 10, 12, 14, 16, 20],
        expected_max_slope: 1.35,
        budget_us_per_unit: 500.0,
        budget_bytes_per_unit: Some(2048.0),
        source: |n| {
            let mut s = String::from(
                "fn next(y: u64, low: y.to_nat() < 101) → u64 { y + 1 }\n\
                 fn f(x: u64) → u64 {\n    let a0 = x;\n",
            );
            for i in 1..=n {
                writeln!(s, "    let a{i} = a{0} * a{0} + x;", i - 1).unwrap();
            }
            writeln!(s, "    if small: a{n} < 100 {{ next(a{n}, by omega) }} else {{ 0 }}\n}}")
                .unwrap();
            s
        },
    },
    ScaleCase {
        name: "dag/rw let-chain",
        bucket: "dag",
        unit: "let",
        imports: &[],
        sizes: &[4, 8, 12, 16, 24, 32, 48],
        expected_max_slope: 1.35,
        budget_us_per_unit: 500.0,
        budget_bytes_per_unit: Some(2048.0),
        source: |n| {
            let mut lhs = String::from("let x0 = a; ");
            let mut rhs = String::from("let y0 = b; ");
            for i in 1..=n {
                write!(lhs, "let x{i} = pair(x{0}, x{0}); ", i - 1).unwrap();
                write!(rhs, "let y{i} = pair(y{0}, y{0}); ", i - 1).unwrap();
            }
            format!(
                "fn pair(x, y: Nat) → Nat {{ x }}\n\
                 theorem t(a, b: Nat, h: a == b): {{ {lhs}x{n} }} == {{ {rhs}y{n} }} {{ rw(h); Refl() }}\n"
            )
        },
    },
    ScaleCase {
        name: "dag/elab let-chain with proofs",
        bucket: "dag",
        unit: "let",
        imports: &[],
        sizes: &[4, 8, 16, 32, 64, 128],
        expected_max_slope: 1.35,
        budget_us_per_unit: 500.0,
        budget_bytes_per_unit: Some(2048.0),
        source: |n| {
            let mut body = String::from("    let x0 = a;\n");
            for i in 1..=n {
                writeln!(body, "    let x{i} = pair(x{0}, x{0});", i - 1).unwrap();
                writeln!(body, "    have p{i}: x{i} == x{i} := Refl();").unwrap();
            }
            format!(
                "fn pair(x, y: Nat) → Nat {{ x }}\n\
                 theorem t(a: Nat): a == a {{\n{body}    Refl()\n}}\n"
            )
        },
    },
    // --- Bucket B: Unary numbers & tactic pathologies ---
    ScaleCase {
        name: "omega/nat literal magnitude",
        bucket: "omega",
        unit: "val",
        imports: &["std::word"],
        sizes: &[16, 64, 256, 1024, 4096, 16384],
        expected_max_slope: 0.35,
        budget_us_per_unit: 5.0,
        budget_bytes_per_unit: None,
        source: |n| {
            format!(
                "theorem t(x: u64, h: x < {n}): ({n} + x).to_nat() = {n} + x.to_nat() {{ by omega }}\n"
            )
        },
    },
    ScaleCase {
        name: "omega/bv resize unary cliff",
        bucket: "omega",
        unit: "bit",
        imports: &["std::word", "std::tactic::bv_decide"],
        sizes: &[4, 6, 8, 10, 12, 14, 16, 20],
        expected_max_slope: 1.8,
        budget_us_per_unit: 1000.0,
        budget_bytes_per_unit: None,
        source: |w| {
            format!(
                "theorem t(i: BitVec({w}), small: i.to_nat() < 3): \
                 (BitVec::of_nat(4) + i.resize(4): BitVec(4)).to_nat() = 4 + i.to_nat() {{\n\
                     have same: (BitVec::of_nat(4) + i.resize(4): BitVec(4)).resize({w}) = BitVec::of_nat(4) + i := by bv_decide;\n\
                     have numbers := cong_fn(λ (x: BitVec({w})) => x.to_nat(), same);\n\
                     by omega\n\
                 }}\n"
            )
        },
    },
    ScaleCase {
        name: "omega/irrelevant hyps",
        bucket: "omega",
        unit: "hyp",
        imports: &["std::word"],
        sizes: &[8, 16, 32, 60],
        expected_max_slope: 1.35,
        budget_us_per_unit: 300.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let vars = join(n, ", ", |i| format!("x{i}"));
            let hyps = join(n, ", ", |i| format!("h{i}: x{i} < {}", i + 10));
            format!("theorem t(a, b: u64, g: a < b, {vars}: u64, {hyps}): a <= b {{ by omega }}\n")
        },
    },
    ScaleCase {
        name: "omega/after sequential loops",
        bucket: "omega",
        unit: "loop",
        imports: &["std::word", "std::core::loop"],
        sizes: &[1, 2, 4, 8, 16],
        expected_max_slope: 1.5,
        budget_us_per_unit: 5000.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let mut s = String::from(
                "fn bump(y: u64, low: y.to_nat() < 101) → u64 { y + 1 }\n\
                 fn run(xs: List<u64>, lim: u64) → u64 {\n    let mut k: u64 := 0;\n",
            );
            for _ in 0..n {
                writeln!(s, "    for x in xs {{ if k < lim {{ k := k + 1; }} }}").unwrap();
            }
            writeln!(s, "    if small: k < 100 {{ bump(k, by omega) }} else {{ 0 }}\n}}").unwrap();
            s
        },
    },
    ScaleCase {
        name: "omega/instance fn hyps",
        bucket: "omega",
        unit: "hyp",
        imports: &["std::word"],
        sizes: &[4, 8, 16, 32, 60],
        expected_max_slope: 1.35,
        budget_us_per_unit: 500.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let vars = join(n, ", ", |i| format!("a{i}"));
            let hyps = join(n, ", ", |i| format!("p{i}: a{i} == measure(x, {i})"));
            format!(
                "class Meas<A> {{ key: A → Nat, law: ∀ z: A, key(z) == key(z) }}\n\
                 inst fn u8_meas → Meas<u8> {{ Meas {{ key: λ z => z.to_nat(), law: λ z => Refl() }} }}\n\
                 fn measure<A: Meas>(x: A, k: Nat) → Nat {{ x.key() + k }}\n\
                 theorem t(x: u8, m: Nat, h: m < 5, {vars}: Nat, {hyps}): m <= 5 {{ by omega }}\n"
            )
        },
    },
    ScaleCase {
        name: "ground/struct field updates",
        bucket: "tactics",
        unit: "field",
        imports: &["std::word", "std::tactic::ground"],
        sizes: &[4, 8, 16, 32, 64],
        expected_max_slope: 1.5,
        budget_us_per_unit: 500.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let fields = join(n, ", ", |i| format!("f{i}: u64"));
            let init = join(n, ", ", |i| format!("f{i}: x"));
            let upd = join(n, ", ", |i| {
                if i == 0 {
                    "f0: y".into()
                } else {
                    format!("f{i}: s.f{i}")
                }
            });
            format!(
                "struct State {{ {fields} }}\n\
                 fn mk(x: u64) → State {{ State {{ {init} }} }}\n\
                 fn set0(s: State, y: u64) → State {{ State {{ {upd} }} }}\n\
                 theorem t(x, y: u64, h: y = 7): (set0(mk(x), y)).f0 = 7 {{ by ground(h, set0, mk) }}\n"
            )
        },
    },
    ScaleCase {
        name: "ground/bitvec equalities",
        bucket: "tactics",
        unit: "eq",
        imports: &["std::word", "std::tactic::ground"],
        sizes: &[4, 8, 16, 32, 60],
        expected_max_slope: 1.5,
        budget_us_per_unit: 500.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let vars = join(n + 1, ", ", |i| format!("a{i}"));
            let hyps = join(n, ", ", |i| format!("h{i}: a{i} = a{}", i + 1));
            let names = join(n, ", ", |i| format!("h{i}"));
            format!(
                "fn bump(x: u64) → u64 {{ x + 1 }}\n\
                 theorem t({vars}: u64, {hyps}): bump(a0) = bump(a{n}) {{ by ground({names}) }}\n"
            )
        },
    },
    ScaleCase {
        name: "omega/distinct bitvec atoms",
        bucket: "omega",
        unit: "atom",
        imports: &["std::word"],
        sizes: &[2, 4, 8, 12],
        expected_max_slope: 1.5,
        budget_us_per_unit: 2000.0,
        budget_bytes_per_unit: None,
        source: |n| {
            // Mirrors `native::elf::sound_deep::check_sym_names_u64_iff`: `n` distinct
            // `read_u64(xs, off + k).to_nat() = v_i` hypotheses sharing head `BitVec::to_nat`,
            // followed by repeated `by omega` checks in the same rich context.
            let vs = join(n, ", ", |i| format!("v{i}"));
            let hyps = join(n, ", ", |i| {
                format!("h{i}: read_word(xs, off + {}).to_nat() = v{i}", i * 8)
            });
            let mut body = String::new();
            for i in 0..n {
                writeln!(
                    body,
                    "    have c{i}: v{i} <= read_word(xs, off + {}).to_nat() := by omega;",
                    i * 8
                )
                .unwrap();
            }
            format!(
                "fn read_word(xs: List<u8>, off: u64) → u64 {{\n\
                 \x20   match xs.drop(off.to_nat()) {{\n\
                 \x20       [] => 0,\n\
                 \x20       [b, ..rest] => b.resize(64) + off,\n\
                 \x20   }}\n\
                 }}\n\
                 theorem t(xs: List<u8>, off: u64, {vs}: ℕ, {hyps}, h_lim: v0 < 10): v0 < 11 {{\n\
                 {body}\
                 \x20   by omega\n\
                 }}\n"
            )
        },
    },
    ScaleCase {
        name: "ground/small fn bitvec eq",
        bucket: "tactics",
        unit: "field",
        imports: &["std::word", "std::tactic::ground"],
        sizes: &[2, 4, 6, 8],
        expected_max_slope: 1.5,
        budget_us_per_unit: 1000.0,
        budget_bytes_per_unit: None,
        source: |n| {
            // Mirrors `x86::Thread::SysCallRuns::SysCall::no_trap_flag`: a small
            // struct-to-bitvec packer where explicit hypotheses already equate
            // `pack(a).bit_at(8) = false` and `pack(b).bit_at(8) = false`, so the goal
            // `(pack(a).bit_at(8) || pack(b).bit_at(8)) = false` should never unfold `pack`.
            let fields = join(n, ", ", |i| format!("b{i}: Bool"));
            let mut expr = String::from("BitVec::of_nat(0, n := 64)");
            for i in 0..n {
                expr = format!(
                    "BitVec::bor({expr}, if f.b{i} {{ BitVec::of_nat({}, n := 64) }} else {{ BitVec::of_nat(0, n := 64) }})",
                    1u64 << i
                );
            }
            format!(
                "struct Flags {{ {fields} }}\n\
                 fn pack(f: Flags) → u64 {{ {expr} }}\n\
                 theorem t(a, b: Flags, h1: pack(a).bit_at(8) = false, h2: pack(b).bit_at(8) = false):\n\
                 \x20   (pack(a).bit_at(8) || pack(b).bit_at(8)) = false {{\n\
                 \x20   by ground(h1, h2)\n\
                 }}\n"
            )
        },
    },
    ScaleCase {
        name: "ground/postponed match args",
        bucket: "tactics",
        unit: "ctor",
        imports: &["std::word", "std::tactic::ground"],
        sizes: &[4, 8, 16, 32],
        expected_max_slope: 1.35,
        budget_us_per_unit: 300.0,
        budget_bytes_per_unit: None,
        source: |n| {
            // Like Outline::step_right, only the argument after both proofs
            // identifies the constructor. Each arm has a large context.
            let ctors = join(n, ", ", |i| format!("K{i}(w: u64)"));
            let arms = join(n, ", ", |i| format!("K{i}(_) => Unit"));
            let fields = join(n, ", ", |i| format!("f{i}: x = x"));
            let hyps = join(n, ", ", |i| format!("h{i}: x = x"));
            format!(
                "inductive Op {{ {ctors} }}\n\
                 fn valid(o: Op) → Sort {{ match o {{ {arms} }} }}\n\
                 struct Ctx(x: u64) {{ {fields} }}\n\
                 theorem use_ok(o: Op, p: valid(o), q: valid(o), e: o = o): Unit {{ () }}\n\
                 theorem t(x: u64, c: Ctx(x), {hyps}, o: Op, e: o = o): Unit {{\n\
                 \x20   match o {{ _ => use_ok(_, by ground, by ground, e) }}\n\
                 }}\n"
            )
        },
    },
    ScaleCase {
        name: "ground/wide record projection",
        bucket: "tactics",
        unit: "field",
        imports: &["std::word", "std::tactic::ground", "std::data::list::mem"],
        sizes: &[4, 8, 16, 32],
        expected_max_slope: 1.35,
        budget_us_per_unit: 400.0,
        budget_bytes_per_unit: None,
        source: |n| {
            // Projecting f0 needs neither the list searches nor the proofs about them.
            let fields = join(n, ", ", |i| format!("f{i}: Bool"));
            let rest = join(n - 1, ", ", |i| format!("f{}: xs.any(λ x => x == {i})", i + 1));
            let claims = join(n - 1, ", ", |i| format!("p{i}: build(xs, b).f{} = false", i + 1));
            format!(
                "struct Head {{ {fields} }}\n\
                 fn build(xs: List<u64>, b: Bool) → Head {{ Head {{ f0: b, {rest} }} }}\n\
                 struct Ctx(xs: List<u64>, b: Bool) {{ {claims} }}\n\
                 theorem t(xs: List<u64>, b: Bool, c: Ctx(xs, b), h: b = true): build(xs, b).f0 = true {{\n\
                 \x20   by ground(h, build, List::any)\n\
                 }}\n"
            )
        },
    },
    ScaleCase {
        name: "ground/rules in wide context",
        bucket: "tactics",
        unit: "eq",
        imports: &["std::word", "std::tactic::ground"],
        sizes: &[8, 16, 32, 64],
        expected_max_slope: 1.45,
        budget_us_per_unit: 400.0,
        budget_bytes_per_unit: None,
        source: |n| {
            // Only the chain matters. None of the quantified rules fits a link.
            let vars = join(n, ", ", |i| format!("a{i}"));
            let hyps = join(n, ", ", |i| format!("h{i}: g({i}) = y({i})"));
            let links = join(n, ", ", |i| format!("e{i}: a{i} = a{}", i + 1));
            let given = join(n, ", ", |i| format!("e{i}"));
            let rules = join(4, ", ", |i| format!("r{i}: ∀ z: Nat, k{i}(z) = z"));
            format!(
                "theorem t(f, g, y, k0, k1, k2, k3: Nat → Nat, {rules}, {vars}, a{n}: Nat,\n\
                 \x20   {hyps}, {links}): f(a0) = f(a{n}) {{ by ground(r0, r1, r2, r3, {given}) }}\n"
            )
        },
    },
    ScaleCase {
        name: "ground/reversed equalities",
        bucket: "tactics",
        unit: "eq",
        imports: &["std::tactic::ground"],
        sizes: &[8, 16, 32, 64, 96],
        expected_max_slope: 1.45,
        budget_us_per_unit: 400.0,
        budget_bytes_per_unit: None,
        source: |n| {
            // Each link would rewrite the right side of the one before.
            let vars = join(n + 1, ", ", |i| format!("a{i}"));
            let links = join(n, ", ", |i| format!("e{i}: a{} = a{}", n - i, n - i - 1));
            let given = join(n, ", ", |i| format!("e{i}"));
            format!(
                "theorem t<A>(f: A → A, {vars}: A, {links}): f(a0) = f(a{n}) {{ by ground({given}) }}\n"
            )
        },
    },
    ScaleCase {
        name: "ground/shared sums",
        bucket: "tactics",
        unit: "double",
        imports: &["std::num::nat", "std::tactic::ground"],
        sizes: &[2, 4, 8, 12, 16, 24, 32],
        expected_max_slope: 1.45,
        budget_us_per_unit: 500.0,
        budget_bytes_per_unit: None,
        source: super::shared_sums,
    },
    ScaleCase {
        name: "tactics/positivity quotients",
        bucket: "tactics",
        unit: "div",
        imports: &["std::algebra::field"],
        sizes: &[2, 4, 8, 16, 32],
        expected_max_slope: 1.5,
        budget_us_per_unit: 1000.0,
        budget_bytes_per_unit: Some(2048.0),
        source: |n| {
            format!(
                "theorem small<F: OrderedField>({{ e: F }}, h: 0 < e): 0 < e{} {{ by positivity }}\n",
                " / 2".repeat(n)
            )
        },
    },
    ScaleCase {
        name: "tactics/rw below binder",
        bucket: "tactics",
        unit: "conj",
        imports: &["std::data::list::language"],
        sizes: &[2, 4, 8, 16, 32],
        expected_max_slope: 1.5,
        budget_us_per_unit: 500.0,
        budget_bytes_per_unit: None,
        source: |n| {
            format!(
                "theorem below(xs, ys: List<Nat>, P: Nat → Nat → Sort, p: Nat → Bool, \
                 h: ∀ a: Nat, {0} ∧ ∀ b: Nat, b ∈ xs ∨ b ∈ ys → P(a, b)): \
                 ∀ a: Nat, {0} ∧ ∀ b ∈ xs ++ ys, P(a, b) {{ rw(Mem::append); h }}\n",
                join(n, " ∧ ", |i| format!("a + {i} ∈ xs.filter(p)"))
            )
        },
    },
    ScaleCase {
        name: "tactics/bv_decide carries",
        bucket: "tactics",
        unit: "bit",
        imports: &["std::tactic::bv_decide"],
        sizes: &[4, 8, 16, 32, 64],
        expected_max_slope: 1.8,
        budget_us_per_unit: 1000.0,
        budget_bytes_per_unit: Some(2048.0),
        source: |n| {
            format!(
                "theorem t(x: BitVec({n})): BitVec::neg(x) == BitVec::add(BitVec::complement(x), BitVec::of_nat(1)) {{ by bv_decide }}\n"
            )
        },
    },
    ScaleCase {
        name: "tactics/bv_decide carry out",
        bucket: "tactics",
        unit: "bit",
        imports: &["std::tactic::bv_decide"],
        sizes: &[8, 16, 32, 64, 128],
        expected_max_slope: 1.8,
        budget_us_per_unit: 1000.0,
        budget_bytes_per_unit: Some(2048.0),
        source: super::carry_out,
    },
    ScaleCase {
        name: "tactics/bv_decide shared sums",
        bucket: "tactics",
        unit: "doubling",
        imports: &["std::tactic::bv_decide"],
        sizes: &[2, 4, 8, 12, 16, 24],
        expected_max_slope: 1.5,
        budget_us_per_unit: 1000.0,
        budget_bytes_per_unit: Some(2048.0),
        source: super::shared_word_sums,
    },
    // --- Bucket C: Elaborator per-decl floor & constant factors ---
    ScaleCase {
        name: "elab/plain defs",
        bucket: "elab",
        unit: "decl",
        imports: &[],
        sizes: &[50, 100, 200, 400, 800],
        expected_max_slope: 1.25,
        budget_us_per_unit: 100.0,
        budget_bytes_per_unit: Some(256.0),
        source: |n| {
            join(n, "\n", |i| match i {
                0 => "fn f0(x: Nat) → Nat { Succ(x) }".into(),
                _ => format!("fn f{i}(x: Nat) → Nat {{ f{}(Succ(x)) }}", i - 1),
            })
        },
    },
    ScaleCase {
        name: "elab/method chain with implicits",
        bucket: "elab",
        unit: "call",
        imports: &["std::data::list::list"],
        sizes: &[8, 16, 32, 64, 128],
        expected_max_slope: 1.35,
        budget_us_per_unit: 200.0,
        budget_bytes_per_unit: None,
        source: |n| {
            format!(
                "fn chain(xs: List<Nat>) → List<Nat> {{ xs{} }}\n",
                ".map(λ x => x + 1)".repeat(n)
            )
        },
    },
    ScaleCase {
        name: "elab/ifs with mut + word",
        bucket: "elab",
        unit: "if",
        imports: &["std::word"],
        sizes: &[4, 8, 16, 32, 64, 128],
        expected_max_slope: 1.35,
        budget_us_per_unit: 300.0,
        budget_bytes_per_unit: None,
        source: |n| {
            format!(
                "fn f(x: u64) → u64 {{ let mut t = x; {} t }}\n",
                join(n, " ", |i| format!("if t < {} {{ t := t * 3; }}", i + 1))
            )
        },
    },
    ScaleCase {
        name: "elab/instances of one class",
        bucket: "elab",
        unit: "inst",
        imports: &[],
        sizes: &[20, 40, 80, 160, 320],
        expected_max_slope: 1.25,
        budget_us_per_unit: 100.0,
        budget_bytes_per_unit: None,
        source: |n| {
            format!(
                "class Pick<A> {{ pick as +: A → A → A }}\n{}\nfn use(x: T0) → T0 {{ x + x }}\n",
                join(n, "\n", |i| format!(
                    "inductive T{i} {{ K{i} }}\ninst fn at{i} → Pick<T{i}> {{ Pick {{ pick: λ x y => x }} }}"
                ))
            )
        },
    },
    ScaleCase {
        name: "elab/conversion unary elimnat",
        bucket: "elab",
        unit: "bit",
        imports: &["std::word"],
        sizes: &[4, 8, 12, 16, 20, 24],
        expected_max_slope: 1.25,
        budget_us_per_unit: 500.0,
        budget_bytes_per_unit: None,
        source: |n| {
            // Mirrors `conversion.rs::reduce_head` receiving a large `Nat` literal on an
            // `ElimNat` whose head differs from the expected side: `k1-arena` checks
            // `repeat_add(2^n, x) = 2 * 2^n + x` in O(1) via `add_step`, whereas
            // `conversion.rs` peels `Lit(2^n)` down by 1 in unary.
            let v: u64 = 1u64 << n;
            format!(
                "fn repeat_add(k, x: ℕ) → ℕ {{ match k {{ 0 => x, _ + 1 with (ih) => 2 + ih }} }}\n\
                 theorem swap(a, b: ℕ, h: a = b): b = a {{ h.symm }}\n\
                 theorem t(x: ℕ, h: repeat_add({v}, x) = {two_v} + x): {two_v} + x = {two_v} + x {{\n\
                 \x20   swap(_, _, h)\n\
                 }}\n",
                two_v = 2 * v,
            )
        },
    },
    ScaleCase {
        name: "elab/deep ctx bind_some",
        bucket: "elab",
        unit: "bind",
        imports: &["std::core::option", "std::data::list::list"],
        sizes: &[16, 32, 64, 128],
        expected_max_slope: 1.5,
        budget_us_per_unit: 500.0,
        budget_bytes_per_unit: None,
        source: |n| {
            // Mirrors `native::elf::bridge::read_pie_program_with_notes_for_implies_raw_deep`:
            // chaining `bind_some(...).trans(bind_some(...))` against `map_opt(f, [x, ..xs])`
            // inside a deep local context of `n` hypotheses (testing `plainer::settle_names`
            // and solved-meta instantiation against O(D^2) App/Lam context-spine walks).
            let mut body = String::new();
            for i in 0..n {
                writeln!(body, "    have k{i}: x{i} = x{i} := Refl();").unwrap();
            }
            let xs = join(n, ", ", |i| format!("x{i}"));
            format!(
                "fn map_opt<A, B>(f: A → Option<B>, xs: List<A>) → Option<List<B>> {{\n\
                 \x20   match xs {{\n\
                 \x20       [] => Some([]),\n\
                 \x20       [a, .._] with (more) => Option::bind(f(a), λ b => Option::bind(more, λ bs => Some([b, ..bs]))),\n\
                 \x20   }}\n\
                 }}\n\
                 theorem bind_some<A, B>({{ o: Option<A> }}, {{ next: A → Option<B> }}, {{ a: A }}, h: o = Some(a)): Option::bind(o, next) = next(a) {{ by rw(h) }}\n\
                 theorem t(\n\
                 \x20   f: ℕ → Option<ℕ>, a: ℕ, rest: List<ℕ>, b: ℕ, bs: List<ℕ>,\n\
                 \x20   {xs}: ℕ,\n\
                 \x20   h1: f(a) = Some(b), h2: map_opt(f, rest) = Some(bs),\n\
                 ): map_opt(f, [a, ..rest]) = Some([b, ..bs]) {{\n\
                 {body}\
                 \x20   bind_some(h1).trans(bind_some(h2))\n\
                 }}\n"
            )
        },
    },
    // --- Bucket D: Kernel evaluation & reduction ---
    ScaleCase {
        name: "kernel/closed bitvec loop",
        bucket: "kernel",
        unit: "iter",
        imports: &["std::word"],
        sizes: &[64, 256, 1024, 4096, 16384],
        expected_max_slope: 1.35,
        budget_us_per_unit: 5.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let mut expected = 1u64;
            for _ in 0..n {
                expected = expected.wrapping_mul(5).wrapping_add(1);
            }
            format!(
                "fn mix(n: Nat, acc: u64) → u64 {{\n\
                     match n generalizing (acc) {{\n\
                         Zero => acc,\n\
                         Succ(m) => mix(m, acc * 5 + 1),\n\
                     }}\n\
                 }}\n\
                 theorem t: mix({n}, 1) = {expected} {{ Refl() }}\n"
            )
        },
    },
    ScaleCase {
        name: "kernel/deep struct proj chain",
        bucket: "kernel",
        unit: "level",
        imports: &[],
        sizes: &[4, 8, 16, 32, 64],
        expected_max_slope: 1.5,
        budget_us_per_unit: 200.0,
        budget_bytes_per_unit: Some(2048.0),
        source: |n| {
            format!(
                "struct R0 {{ x: Nat, p: x == x }}\n{}\nfn deep(r: R{n}) → Nat {{ r{}.x }}\n",
                join(n, "\n", |i| format!(
                    "struct R{} {{ parent: R{i}, q: parent == parent }}",
                    i + 1
                )),
                ".parent".repeat(n)
            )
        },
    },
    // --- Expanded narrow-part tactics ---
    ScaleCase {
        name: "tactics/omega div+mod",
        bucket: "omega",
        unit: "term",
        imports: &["std::word"],
        sizes: &[4, 8, 16, 32],
        expected_max_slope: 1.5,
        budget_us_per_unit: 500.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let xs = join(n, ", ", |i| format!("x{i}"));
            let hyps = join(n, ", ", |i| format!("h{i}: x{i} < {}", (i + 2) * 8));
            let sum = join(n, " + ", |i| format!("x{i} / 2 + x{i} % 2"));
            let bound: usize = (0..n).map(|i| (i + 2) * 8).sum();
            format!("theorem t({xs}: ℕ, {hyps}): {sum} <= {bound} {{ by omega }}\n")
        },
    },
    ScaleCase {
        name: "tactics/omega case splits",
        bucket: "omega",
        unit: "hyp",
        imports: &["std::core"],
        sizes: &[4, 8, 16, 32, 60],
        expected_max_slope: 1.5,
        budget_us_per_unit: 300.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let xs = join(n, ", ", |i| format!("x{i}"));
            let hyps = join(n, ", ", |i| format!("h{i}: x{i} == 0 ∨ x{i} == 2"));
            format!("theorem t({xs}: Nat, {hyps}): x0 != 1 {{ by omega }}\n")
        },
    },
    ScaleCase {
        name: "tactics/linarith chain",
        bucket: "tactics",
        unit: "bound",
        imports: &["std::algebra::ordered_ring"],
        sizes: &[4, 8, 16, 32],
        expected_max_slope: 2.0,
        budget_us_per_unit: 1000.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let xs = join(n + 1, ", ", |i| format!("x{i}"));
            let hyps = join(n, ", ", |i| format!("h{i}: x{i} <= x{}", i + 1));
            let args = join(n, ", ", |i| format!("h{i}"));
            format!(
                "theorem t<K: OrderedRing>({{ {xs}: K }}, {hyps}): x0 <= x{n} {{ by linarith({args}) }}\n"
            )
        },
    },
    ScaleCase {
        name: "tactics/ring polynomials",
        bucket: "tactics",
        unit: "var",
        imports: &["std::tactic::arith::ring"],
        sizes: &[4, 8, 16, 32],
        expected_max_slope: 2.0,
        budget_us_per_unit: 1000.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let xs = join(n, ", ", |i| format!("x{i}"));
            let fwd = join(n, " + ", |i| format!("x{i}"));
            let rev = join(n, " + ", |i| format!("x{}", n - 1 - i));
            format!("theorem t<K: CommRing>({xs}: K): {fwd} ≈ {rev} {{ by ring }}\n")
        },
    },
    ScaleCase {
        name: "tactics/simp rules",
        bucket: "tactics",
        unit: "rule",
        imports: &[],
        sizes: &[4, 8, 16, 32, 64],
        expected_max_slope: 1.5,
        budget_us_per_unit: 300.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let hyps = join(n, ", ", |i| format!("h{i}: a({i}) == a({n})"));
            let names = join(n, ", ", |i| format!("h{i}"));
            format!("axiom a(n: Nat): Nat;\ntheorem t({hyps}): a(0) == a({n}) {{ by simp({names}) }}\n")
        },
    },
    ScaleCase {
        name: "tactics/grind congruence",
        bucket: "tactics",
        unit: "eq",
        imports: &[],
        sizes: &[4, 8, 12, 16, 24],
        expected_max_slope: 1.5,
        budget_us_per_unit: 300.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let vars = join(n + 1, ", ", |i| format!("a{i}"));
            let hyps = join(n, ", ", |i| format!("h{i}: a{i} == a{}", i + 1));
            format!("axiom f(n: Nat): Nat;\ntheorem t({vars}: Nat, {hyps}): f(a0) == f(a{n}) {{ by grind }}\n")
        },
    },
    ScaleCase {
        name: "tactics/rw flat chain",
        bucket: "tactics",
        unit: "step",
        imports: &[],
        sizes: &[4, 8, 16, 32, 64],
        expected_max_slope: 1.5,
        budget_us_per_unit: 300.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let hyps = join(n, ", ", |i| format!("h{i}: a({i}) == a({})", i + 1));
            let names = join(n, ", ", |i| format!("h{i}"));
            format!("axiom a(n: Nat): Nat;\ntheorem t({hyps}): a(0) == a({n}) {{ by rw({names}) }}\n")
        },
    },
    ScaleCase {
        name: "tactics/decide closed",
        bucket: "tactics",
        unit: "term",
        imports: &["std::word"],
        sizes: &[4, 8, 16, 32, 64],
        expected_max_slope: 1.5,
        budget_us_per_unit: 300.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let mut sum = 0u64;
            for i in 0..n {
                sum = sum.wrapping_add(((i as u64).wrapping_mul(37) ^ 0x5a) & 0xff);
            }
            let expr = join(n, " + ", |i| format!("((({i}: u64) * 37 ⊕ 0x5a) & 0xff)"));
            format!("theorem t: ({expr}) = ({sum}: u64) {{ by decide }}\n")
        },
    },
    ScaleCase {
        name: "tactics/bv_decide bitwise",
        bucket: "tactics",
        unit: "bit",
        imports: &["std::tactic::bv_decide"],
        sizes: &[4, 8, 16, 32, 64],
        expected_max_slope: 1.8,
        budget_us_per_unit: 1000.0,
        budget_bytes_per_unit: Some(2048.0),
        source: |n| {
            format!(
                "theorem t(x, y: BitVec({n})): BitVec::bxor(BitVec::bxor(x, y), y) == x {{ by bv_decide }}\n"
            )
        },
    },
    // --- Expanded narrow-part elaborator ---
    ScaleCase {
        name: "elab/match exhaustiveness",
        bucket: "elab",
        unit: "ctor",
        imports: &[],
        sizes: &[8, 16, 32, 64, 128],
        expected_max_slope: 1.5,
        budget_us_per_unit: 200.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let ctors = join(n, ", ", |i| format!("K{i}(v: Nat)"));
            let arms = join(n, ", ", |i| format!("K{i}(v) => Succ(v)"));
            format!("inductive Tag {{ {ctors} }}\nfn tag_val(t: Tag) → Nat {{ match t {{ {arms} }} }}\n")
        },
    },
    ScaleCase {
        name: "elab/while loop state",
        bucket: "elab",
        unit: "var",
        imports: &["std::word", "std::core::loop"],
        sizes: &[2, 4, 8, 16, 32, 64],
        expected_max_slope: 1.8,
        budget_us_per_unit: 2000.0,
        budget_bytes_per_unit: None,
        source: super::while_state,
    },
    ScaleCase {
        name: "elab/have chain",
        bucket: "elab",
        unit: "have",
        imports: &[],
        sizes: &[8, 16, 32, 64, 128],
        expected_max_slope: 1.35,
        budget_us_per_unit: 200.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let mut body = String::new();
            for i in 0..n {
                writeln!(body, "    have h{i}: x == x := Refl();").unwrap();
            }
            format!("theorem t(x: Nat): x == x {{\n{body}    h{}\n}}\n", n - 1)
        },
    },
    ScaleCase {
        name: "elab/decreases wf recursion",
        bucket: "elab",
        unit: "arm",
        imports: &["std::word"],
        sizes: &[2, 4, 8, 16, 32, 64],
        expected_max_slope: 1.8,
        budget_us_per_unit: 2000.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let mut s = String::from("fn step_down(k: ℕ) → ℕ decreases k {\n    if k == 0 {\n        0\n");
            for i in 1..n {
                writeln!(s, "    }} else if k == {i} {{\n        {i} + step_down(k - 1)").unwrap();
            }
            writeln!(s, "    }} else {{\n        1 + step_down(k - 1)\n    }}\n}}").unwrap();
            s
        },
    },
    ScaleCase {
        name: "elab/operator dispatch",
        bucket: "elab",
        unit: "op",
        imports: &["std::word"],
        sizes: &[8, 16, 32, 64, 128],
        expected_max_slope: 1.35,
        budget_us_per_unit: 200.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let expr = join(n, " + ", |i| format!("(x * {} ⊕ {})", (i % 7) + 1, i));
            format!("fn poly(x: u64) → u64 {{ {expr} }}\n")
        },
    },
    ScaleCase {
        name: "elab/struct with update",
        bucket: "elab",
        unit: "field",
        imports: &[],
        sizes: &[4, 8, 16, 32, 64],
        expected_max_slope: 1.5,
        budget_us_per_unit: 200.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let fields = join(n, ", ", |i| format!("f{i}: Nat"));
            let init = join(n, ", ", |i| format!("f{i}: x"));
            format!(
                "struct Rec {{ {fields} }}\n\
                 fn mk(x: Nat) → Rec {{ Rec {{ {init} }} }}\n\
                 fn bump(r: Rec, y: Nat) → Rec {{ r with {{ f0 = y }} }}\n\
                 theorem t(x, y: Nat): (bump(mk(x), y)).f0 == y {{ Refl() }}\n"
            )
        },
    },
    // --- Expanded narrow-part kernel evaluation ---
    ScaleCase {
        name: "kernel/nat div+mod",
        bucket: "kernel",
        unit: "op",
        imports: &["std::num::nat"],
        sizes: &[8, 16, 32, 64, 128],
        expected_max_slope: 1.35,
        budget_us_per_unit: 200.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let mut expected = 0u64;
            for i in 0..n as u64 {
                let v = 1_000_000_000 + i * 7919;
                let d = (i % 13) + 3;
                expected += (v / d) + (v % d);
            }
            let expr = join(n, " + ", |i| {
                let v = 1_000_000_000u64 + (i as u64) * 7919;
                let d = (i as u64 % 13) + 3;
                format!("({v} / {d} + {v} % {d})")
            });
            format!("theorem t: {expr} = {expected} {{ Refl() }}\n")
        },
    },
    ScaleCase {
        name: "kernel/bitvec arith+bitwise",
        bucket: "kernel",
        unit: "op",
        imports: &["std::word"],
        sizes: &[8, 16, 32, 64, 128],
        expected_max_slope: 1.35,
        budget_us_per_unit: 200.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let mut acc = 0x1234_5678_9abc_def0u64;
            let mut body = String::from("    let x0: u64 := 0x123456789abcdef0;\n");
            for i in 1..=n {
                let k = (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
                let sh = (i % 17) + 1;
                acc = (acc.wrapping_add(k) ^ (acc >> sh)).wrapping_mul(5);
                writeln!(
                    body,
                    "    let x{i}: u64 := ((x{0} + {k}) ⊕ (x{0} >> {sh})) * 5;",
                    i - 1
                )
                .unwrap();
            }
            format!("fn hash_chain → u64 {{\n{body}    x{n}\n}}\ntheorem t: hash_chain = {acc} {{ Refl() }}\n")
        },
    },
    ScaleCase {
        name: "kernel/inductive list rec",
        bucket: "kernel",
        unit: "elem",
        imports: &["std::data::list::list"],
        sizes: &[16, 32, 64, 128, 256],
        expected_max_slope: 1.5,
        budget_us_per_unit: 100.0,
        budget_bytes_per_unit: None,
        source: |n| {
            let elems = join(n, ", ", |i| (i % 17).to_string());
            format!(
                "fn build → List<Nat> {{ [{elems}] }}\n\
                 theorem t: rev_fast(build).len() = {n} {{ Refl() }}\n"
            )
        },
    },
];

pub fn default_cache_dir() -> PathBuf {
    PathBuf::from(DEFAULT_CACHE)
}

/// Discover all transitive stdlib files required by `imports` and mark them `library = true`.
fn discover_library_sources(imports: &BTreeSet<&str>) -> Result<Vec<files::Source>, String> {
    if imports.is_empty() {
        return Ok(vec![]);
    }
    let root = Path::new(LIB_ROOT);
    let paths: Vec<PathBuf> = imports
        .iter()
        .map(|name| {
            let mut p = root.to_path_buf();
            for seg in name.split("::") {
                p.push(seg);
            }
            p.set_extension("hthr");
            p
        })
        .collect();
    let refs: Vec<&Path> = paths.iter().map(PathBuf::as_path).collect();
    let mut sources = files::discover_all(&refs, root)?;
    for s in &mut sources {
        s.library = true;
        s.entry = false;
    }
    Ok(sources)
}

/// Run all `SCALE_CASES` matching `only` with per-size time cap `limit_ns`.
pub fn run_cases(only: &str, limit_ns: u64, lib_cache: &Path) -> Result<Vec<ScaleSeries>, String> {
    let selected: Vec<&ScaleCase> = SCALE_CASES
        .iter()
        .filter(|c| c.name.contains(only))
        .collect();
    let needed: BTreeSet<&str> = selected
        .iter()
        .flat_map(|c| c.imports.iter().copied())
        .collect();

    let tmp_root = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../../target/perf/scale"))
        .join(std::process::id().to_string());
    let _ = fs::remove_dir_all(&tmp_root);
    fs::create_dir_all(&tmp_root).map_err(|e| e.to_string())?;
    let own_cache = tmp_root.join("own-cache");
    fs::create_dir_all(&own_cache).map_err(|e| e.to_string())?;
    fs::create_dir_all(lib_cache).map_err(|e| e.to_string())?;

    let lib_sources = discover_library_sources(&needed)?;
    let opened = if lib_sources.is_empty() {
        None
    } else {
        let t0 = Instant::now();
        let caches = Caches { own: &own_cache, library: lib_cache };
        let opened = open_files(caches, &lib_sources).map_err(|e| format!("open stdlib: {e}"))?;
        let misses = opened.checked.len();
        eprintln!(
            "[scale] stdlib ready ({} modules, {} cache misses) in {:.2} s",
            opened.modules.len(),
            misses,
            t0.elapsed().as_secs_f64()
        );
        trace::take();
        Some(opened)
    };

    let mut out = Vec::with_capacity(selected.len());
    for (idx, case) in selected.iter().enumerate() {
        let series = if case.imports.is_empty() {
            run_standalone_case(case, limit_ns)
        } else {
            run_imported_case(
                idx,
                case,
                opened.as_ref().unwrap(),
                Caches { own: &own_cache, library: lib_cache },
                &tmp_root,
                limit_ns,
            )
        };
        out.push(series);
    }

    let _ = fs::remove_dir_all(&tmp_root);
    Ok(out)
}

fn run_standalone_case(case: &ScaleCase, limit_ns: u64) -> ScaleSeries {
    let mut points = Vec::new();
    let mut stopped = None;
    let mut serial = 0usize;
    'sizes: for &n in case.sizes {
        let body = (case.source)(n);
        let source_bytes = body.len();
        let mut best_work = u64::MAX;
        let mut best_phases = Phases::default();
        let mut best_steps = (0u64, 0u64);
        let mut out_bytes = 0usize;
        let wall = Instant::now();

        for run in 0..3u32 {
            serial += 1;
            let source = format!("namespace Run{serial} {{\n{body}\n}}");
            let mut module = Module::with_interning(true);
            trace::take();
            let before = module.steps();
            let mut batch = Vec::new();
            let res: Result<usize, String> = (|| {
                let _job = trace::job("module", || case.name.to_owned());
                let p_parse = trace::phase("parse");
                let ast = parse_file(&source);
                drop(p_parse);
                if let Some(e) = ast.errors.first() {
                    return Err(e.describe(&source));
                }
                module.extend_with(&ast, |d| batch.push(d)).map_err(|e| e.message)?;
                let p_write = trace::phase("write");
                let decls = module.reference_batch(0, &batch).map_err(|e| format!("{e:?}"))?;
                let bytes = wire::encode(&decls).map_err(|e| format!("{e:?}"))?.len();
                drop(p_write);
                Ok(bytes)
            })();
            let after = module.steps();
            let jobs = trace::take();
            match res {
                Err(why) => {
                    if run == 0 {
                        stopped = Some((n, why));
                    }
                    break 'sizes;
                }
                Ok(bytes) => {
                    let (phases, _, _) = Phases::from_jobs(&jobs);
                    let work = phases.work_total();
                    if work < best_work {
                        best_work = work;
                        best_phases = phases;
                        best_steps = (after.0 - before.0, after.1 - before.1);
                        out_bytes = bytes;
                    }
                }
            }
            if best_work >= 15_000_000 || wall.elapsed().as_nanos() as u64 >= 2 * limit_ns {
                break;
            }
        }
        points.push(ScalePoint {
            n,
            work_ns: best_work,
            import_ns: 0,
            phases: best_phases,
            elab_steps: best_steps.0,
            kernel_steps: best_steps.1,
            source_bytes,
            out_bytes,
        });
        if best_work > limit_ns {
            break;
        }
    }
    ScaleSeries {
        name: case.name,
        bucket: case.bucket,
        unit: case.unit,
        expected_max_slope: case.expected_max_slope,
        budget_us_per_unit: case.budget_us_per_unit,
        budget_bytes_per_unit: case.budget_bytes_per_unit,
        points,
        stopped,
    }
}

fn run_imported_case(
    case_idx: usize,
    case: &ScaleCase,
    opened: &Opened<'_>,
    caches: Caches<'_>,
    tmp_root: &Path,
    limit_ns: u64,
) -> ScaleSeries {
    let mut points = Vec::new();
    let mut stopped = None;
    let imports_header: String = case
        .imports
        .iter()
        .map(|imp| format!("import {imp};\n"))
        .collect();
    let import_names: Vec<String> = case.imports.iter().map(|&s| s.to_owned()).collect();

    'sizes: for &n in case.sizes {
        let body = (case.source)(n);
        let text = format!("{imports_header}{body}");
        let source_bytes = body.len();
        let mut best_work = u64::MAX;
        let mut best_import = u64::MAX;
        let mut best_phases = Phases::default();
        let mut best_steps = (0u64, 0u64);
        let mut out_bytes = 0usize;
        let wall = Instant::now();

        for run in 0..3u32 {
            let mod_name = format!("bench_case_{case_idx}_n{n}_r{run}");
            let src = files::Source {
                path: tmp_root.join(format!("{mod_name}.hthr")),
                text: text.clone(),
                name: mod_name.clone(),
                imports: import_names.clone(),
                library: false,
                entry: true,
                refused: vec![],
                ..Default::default()
            };
            trace::take();
            let srcs = [src];
            let ext = opened.extend(caches, &srcs);
            let jobs = trace::take();
            match ext {
                Err(e) => {
                    if run == 0 {
                        stopped = Some((n, e.to_string()));
                    }
                    break 'sizes;
                }
                Ok(ext) => {
                    let (phases, elab_steps, kernel_steps) = Phases::from_jobs(&jobs);
                    let work = phases.work_total();
                    let imp = phases.import_total();
                    let seg_bytes = ext
                        .modules
                        .get(&mod_name)
                        .map_or(0, |s| s.disk_bytes() as usize);
                    if work < best_work {
                        best_work = work;
                        best_import = imp;
                        best_phases = phases;
                        best_steps = (elab_steps, kernel_steps);
                        out_bytes = seg_bytes;
                    } else if imp < best_import {
                        best_import = imp;
                    }
                }
            }
            if best_work >= 15_000_000 || wall.elapsed().as_nanos() as u64 >= 2 * limit_ns {
                break;
            }
        }
        points.push(ScalePoint {
            n,
            work_ns: best_work,
            import_ns: best_import,
            phases: best_phases,
            elab_steps: best_steps.0,
            kernel_steps: best_steps.1,
            source_bytes,
            out_bytes,
        });
        if best_work > limit_ns || wall.elapsed().as_nanos() as u64 > 3 * limit_ns {
            break;
        }
    }

    ScaleSeries {
        name: case.name,
        bucket: case.bucket,
        unit: case.unit,
        expected_max_slope: case.expected_max_slope,
        budget_us_per_unit: case.budget_us_per_unit,
        budget_bytes_per_unit: case.budget_bytes_per_unit,
        points,
        stopped,
    }
}

/// Multi-module project scaling point with full phase breakdown and disk cache size.
#[derive(Clone, Debug)]
pub struct ProjectPoint {
    pub n: usize,
    pub cold_ns: u64,
    pub warm_ns: u64,
    pub edit_leaf_ns: u64,
    pub edit_root_ns: u64,
    pub phases: Phases,
    pub cache_bytes: u64,
}

#[derive(Clone, Debug)]
pub struct ProjectSeries {
    pub name: &'static str,
    pub expected_max_slope: f64,
    pub points: Vec<ProjectPoint>,
}

impl ProjectSeries {
    pub fn cold_slope(&self) -> Option<f64> {
        let rows: Vec<_> = self.points.iter().filter(|p| p.cold_ns >= 100_000).collect();
        let rows = if rows.len() >= 3 { &rows[rows.len() - 3..] } else { &rows[..] };
        if rows.len() < 2 {
            return None;
        }
        let (a, b) = (rows[0], rows[rows.len() - 1]);
        Some((b.cold_ns as f64 / a.cold_ns as f64).ln() / (b.n as f64 / a.n as f64).ln())
    }

    pub fn flags(&self) -> Vec<&'static str> {
        let mut out = Vec::new();
        if let Some(s) = self.cold_slope() {
            if s >= 1.8 {
                out.push("QUAD");
            } else if s > self.expected_max_slope {
                out.push("SUPERLIN");
            }
        }
        if let Some(p) = self.points.last()
            && p.n > 0
            && p.cache_bytes / p.n as u64 > 64 * 1024
        {
            out.push("HIGH_DISK");
        }
        if out.is_empty() {
            out.push("OK");
        }
        out
    }
}

pub struct ScaleProject {
    pub name: &'static str,
    pub expected_max_slope: f64,
    pub sizes: &'static [usize],
    pub file: fn(usize, usize) -> String,
}

fn plain_body(i: usize, from: Option<usize>) -> String {
    let inner = from.map_or("Succ(x)".into(), |j| format!("f{j}(Succ(x))"));
    format!(
        "fn f{i}(x: Nat) → Nat {{ {inner} }}\n\
         struct R{i} {{ a: Nat, b: a == a }}\n\
         theorem t{i}(x: Nat): f{i}(x) == f{i}(x) {{ Refl() }}\n"
    )
}

pub const SCALE_PROJECTS: &[ScaleProject] = &[
    ScaleProject {
        name: "proj/chain",
        expected_max_slope: 1.35,
        sizes: &[8, 16, 32, 64, 128],
        file: |i, _| match i {
            0 => plain_body(0, None),
            _ => format!("import m{};\n{}", i - 1, plain_body(i, Some(i - 1))),
        },
    },
    ScaleProject {
        name: "proj/fan-in",
        expected_max_slope: 1.35,
        sizes: &[8, 16, 32, 64, 128],
        file: |i, n| match i {
            0 => plain_body(0, None),
            _ if i + 1 == n => format!(
                "{}{}",
                (1..i).map(|j| format!("import m{j};\n")).collect::<String>(),
                plain_body(i, Some(i - 1))
            ),
            _ => format!("import m0;\n{}", plain_body(i, Some(0))),
        },
    },
    ScaleProject {
        name: "proj/instances-across-modules",
        expected_max_slope: 1.35,
        sizes: &[8, 16, 32, 64],
        file: |i, _| match i {
            0 => String::from(
                "class Tag<A> { tag: A → Nat }\n\
                 inductive T0 { K0 }\n\
                 inst fn tag0 → Tag<T0> { Tag { tag: λ _ => 0 } }\n\
                 fn use0(x: T0) → Nat { x.tag() }\n",
            ),
            _ => format!(
                "import m{};\n\
                 inductive T{i} {{ K{i} }}\n\
                 inst fn tag{i} → Tag<T{i}> {{ Tag {{ tag: λ _ => {i} }} }}\n\
                 fn use{i}(x: T{i}, y: T{}) → Nat {{ x.tag() + y.tag() }}\n",
                i - 1,
                i - 1
            ),
        },
    },
    ScaleProject {
        name: "proj/tactic-in-leaf",
        expected_max_slope: 1.35,
        sizes: &[8, 16, 32, 64],
        file: |i, n| match i {
            0 => plain_body(0, None),
            _ if i + 1 == n => format!(
                "import m{};\n\
                 {}\
                 theorem leaf_omega(x, y: Nat, h: x <= y): x <= y + 1 {{ by omega }}\n\
                 theorem leaf_rw(a, b: Nat, h: a == b): f{}(a) == f{}(b) {{ rw(h); Refl() }}\n",
                i - 1,
                plain_body(i, Some(i - 1)),
                i - 1,
                i - 1
            ),
            _ => format!("import m{};\n{}", i - 1, plain_body(i, Some(i - 1))),
        },
    },
    ScaleProject {
        name: "proj/fan-out-unchanged",
        expected_max_slope: 1.35,
        sizes: &[8, 16, 32, 64, 128],
        file: |i, _| match i {
            0 => plain_body(0, None),
            _ => format!("import m0;\n{}", plain_body(i, Some(0))),
        },
    },
    ScaleProject {
        name: "proj/wide-decls",
        expected_max_slope: 1.35,
        sizes: &[4, 8, 16, 32],
        file: |i, n| {
            let mut s = String::new();
            if i + 1 == n {
                for j in 0..i {
                    writeln!(s, "import m{j};").unwrap();
                }
            }
            for k in 0..20 {
                if k == 0 {
                    writeln!(s, "fn m{i}_f0(x: Nat) → Nat {{ Succ(x) }}").unwrap();
                } else {
                    writeln!(s, "fn m{i}_f{k}(x: Nat) → Nat {{ m{i}_f{}(Succ(x)) }}", k - 1).unwrap();
                }
            }
            if i + 1 == n {
                writeln!(s, "theorem wide_ok(x: Nat): m0_f19(x) == m0_f19(x) {{ Refl() }}").unwrap();
            }
            s
        },
    },
];

fn dir_size(path: &Path) -> u64 {
    let mut total = 0u64;
    let Ok(entries) = fs::read_dir(path) else { return 0 };
    for entry in entries.flatten() {
        let p = entry.path();
        if let Ok(m) = fs::symlink_metadata(&p) {
            if m.is_dir() {
                total += dir_size(&p);
            } else if m.is_file() {
                total += m.len();
            }
        }
    }
    total
}

fn every_file(dir: &Path, n: usize) -> Result<Vec<files::Source>, String> {
    let paths: Vec<_> = (0..n).map(|i| dir.join(format!("m{i}.hthr"))).collect();
    let refs: Vec<_> = paths.iter().map(PathBuf::as_path).collect();
    files::discover_all(&refs, dir)
}

/// Run all `SCALE_PROJECTS` matching `only`, stopping a project once `cold_ns > 8 * limit_ns`.
pub fn run_projects(only: &str, limit_ns: u64) -> Result<Vec<ProjectSeries>, String> {
    let root = PathBuf::from(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../target/perf/scale-projects"
    ))
    .join(std::process::id().to_string());
    let mut out = Vec::new();
    for proj in SCALE_PROJECTS.iter().filter(|p| p.name.contains(only)) {
        let mut points = Vec::new();
        for &n in proj.sizes {
            let _ = fs::remove_dir_all(&root);
            fs::create_dir_all(&root).map_err(|e| e.to_string())?;
            for i in 0..n {
                fs::write(root.join(format!("m{i}.hthr")), (proj.file)(i, n))
                    .map_err(|e| e.to_string())?;
            }
            let cache = root.join("cache");
            let run_once = || -> Result<(u64, Build, Phases), String> {
                trace::take();
                let t0 = Instant::now();
                let all = every_file(&root, n)?;
                let build = build_files(&cache, &all).map_err(|e| e.to_string())?;
                let wall = t0.elapsed().as_nanos() as u64;
                let (phases, _, _) = Phases::from_jobs(&trace::take());
                Ok((wall, build, phases))
            };
            let (cold_ns, _, cold_phases) = run_once()?;
            let cache_bytes = dir_size(&cache);
            let warm_ns = run_once()?.0.min(run_once()?.0);

            let edit = |i: usize| -> Result<u64, String> {
                fs::write(
                    root.join(format!("m{i}.hthr")),
                    (proj.file)(i, n) + "fn extra_bench(x: Nat) → Nat { x }\n",
                )
                .map_err(|e| e.to_string())?;
                let (ns, build, _) = run_once()?;
                if build.checked.is_empty() {
                    return Err(format!("edit m{i} in {} did not recheck", proj.name));
                }
                Ok(ns)
            };
            let edit_leaf_ns = edit(n - 1)?;
            let edit_root_ns = edit(0)?;
            points.push(ProjectPoint {
                n,
                cold_ns,
                warm_ns,
                edit_leaf_ns,
                edit_root_ns,
                phases: cold_phases,
                cache_bytes,
            });
            if cold_ns > limit_ns.saturating_mul(8) {
                break;
            }
        }
        out.push(ProjectSeries {
            name: proj.name,
            expected_max_slope: proj.expected_max_slope,
            points,
        });
    }
    let _ = fs::remove_dir_all(&root);
    Ok(out)
}
