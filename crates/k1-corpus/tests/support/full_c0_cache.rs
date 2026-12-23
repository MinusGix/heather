#![forbid(unsafe_code)]

use heather_k1::wire;
use heather_k1_modules::{Segment, build_file};
use std::{env, fs, path::Path, process::Command, time::Instant};

fn peak_kib() -> u128 {
    fs::read_to_string("/proc/self/status")
        .unwrap()
        .lines()
        .find_map(|s| s.strip_prefix("VmHWM:"))
        .unwrap()
        .split_whitespace()
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

const FUEL: u64 = 100_000_000;

// A separate process for every phase makes VmHWM attributable to the phase.
// `verify` checks the cold project with both kernels. An edit's phase checks
// the one module that it rechecked, after stopping the timer. Every other
// module is still the segment checked before, which its snapshot shows: the
// same interface, and the same hash of each proof.
fn build(dir: &Path, phase: &str) {
    let start = Instant::now();
    let b = build_file(&dir.join("cache"), &dir.join("entry.hthr"), Some(dir)).unwrap();
    let ns = start.elapsed().as_nanos();
    let rss = peak_kib();
    match phase {
        "cold" => assert_eq!(b.checked, b.modules.keys().cloned().collect()),
        "warm" => assert!(b.checked.is_empty()),
        name => {
            assert_eq!(b.checked, [name.to_owned()].into());
            b.verify_segment(name, FUEL).unwrap();
            b.verify_segment_arena(name, FUEL).unwrap();
        }
    }
    let mut slots = 0;
    let mut segments = 0;
    let mut registry = 0;
    for (name, m) in &b.modules {
        slots += m.declarations().len();
        segments += fs::metadata(m.path()).unwrap().len();
        assert_eq!(m.load_registry().unwrap(), m.registry_delta);
        if m.registry_path().exists() {
            registry += fs::metadata(m.registry_path()).unwrap().len();
        }
        let state = dir.join(format!("{name}.snapshot"));
        let snapshot = snapshot(m);
        if phase != "cold" {
            let old = fs::read_to_string(&state).unwrap();
            assert_eq!(old.lines().next(), snapshot.lines().next());
            assert_eq!(old.lines().count(), snapshot.lines().count());
            let changed = old
                .lines()
                .zip(snapshot.lines())
                .filter(|(a, b)| a != b)
                .count();
            assert_eq!(changed, usize::from(phase == name), "{name} changed proofs");
        }
        fs::write(state, snapshot).unwrap();
    }
    assert!(segments > 0 && registry > 0);
    println!(
        "{ns} {rss} {segments} {registry} {slots} {}",
        b.modules.len()
    );
}

// Check every declaration of the project that a directory's last phase left.
// The edits stay in place, so a worker's last project links all of its edited
// proofs. The k1 kernel takes many times longer than the arena for a whole
// project. It checks the cold one here, and each edited module in its phase.
fn verify(dir: &Path, k1: bool) {
    let b = build_file(&dir.join("cache"), &dir.join("entry.hthr"), Some(dir)).unwrap();
    assert!(b.checked.is_empty());
    for (name, m) in &b.modules {
        let state = fs::read_to_string(dir.join(format!("{name}.snapshot"))).unwrap();
        assert_eq!(state, snapshot(m), "{name}");
    }
    b.verify_project_arena(FUEL).unwrap();
    if k1 {
        b.verify_project_k1(FUEL).unwrap();
    }
}

// The interface of a module on one line, then the hash of each proof.
fn snapshot(m: &Segment) -> String {
    let mut out = format!("{:?}\n", m.interface());
    for d in m.declarations() {
        if let Some(hash) = d.proof {
            out.push_str(&format!("{} {hash:?}\n", d.name));
        }
    }
    out
}

fn replay(path: &Path) {
    let bytes = fs::read(path).unwrap();
    let start = Instant::now();
    // Wire replay shares one budget across all 25 modules.
    let env = wire::replay(
        &bytes,
        wire::Limits {
            fuel: 400_000_000,
            ..wire::Limits::default()
        },
    )
    .unwrap();
    println!(
        "{} {} {} {}",
        start.elapsed().as_nanos(),
        peak_kib(),
        bytes.len(),
        env.len()
    );
}
fn phase(dir: &Path, name: &str) -> Vec<u128> {
    let out = Command::new(env::current_exe().unwrap())
        .arg("--phase")
        .arg(dir)
        .arg(name)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{name}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout)
        .unwrap()
        .split_whitespace()
        .map(|s| s.parse().unwrap())
        .collect()
}
fn copy_tree(src: &Path, dst: &Path) {
    fs::create_dir(dst).unwrap();
    for item in fs::read_dir(src).unwrap() {
        let item = item.unwrap();
        let target = dst.join(item.file_name());
        if item.file_type().unwrap().is_dir() {
            copy_tree(&item.path(), &target);
        } else {
            fs::copy(item.path(), target).unwrap();
        }
    }
}

fn sample(root: &Path, dir: &Path, all: bool) -> [u128; 15] {
    fs::create_dir(dir).unwrap();
    let mut count = 0;
    for item in fs::read_dir(root).unwrap() {
        let path = item.unwrap().path();
        if path.extension().is_some_and(|s| s == "hthr") {
            fs::copy(&path, dir.join(path.file_name().unwrap())).unwrap();
            count += 1;
        }
    }
    let cold = phase(dir, "cold");
    assert_eq!(cold[5], count);
    let warm = phase(dir, "warm");
    assert_eq!(cold[2..], warm[2..]);
    let edits = [
        (
            "k0_5_arena",
            "FReload(S0, 4) { Refl() }",
            "FReload(S0, 4) { sym<FCmd>(Refl()) }",
        ),
        (
            "k0_5_check",
            "FReload(S0, 3) { Refl() }",
            "FReload(S0, 3) { sym<FCmd>(Refl()) }",
        ),
        (
            "k0_5_whnf",
            "S1)))) { Refl() }",
            "S1)))) { sym<FCmd>(Refl()) }",
        ),
        (
            "k0_5_elf",
            "== 232 { Refl() }",
            "== 232 { sym<Nat>(Refl()) }",
        ),
        (
            "k0_5_dag",
            ") + 5 = ring();",
            ") + 5 { let h: (x + 5) + 10 == (((x + 5) + 2) + 3) + 5 = ring(); sym<Nat>(sym<Nat>(h)) }",
        ),
        (
            "k0_5_conv_sound",
            "subBottom(b, d, h)",
            "below(b, d, d, subBottom(b, d, h), sameLe(d))",
        ),
        (
            "k0_5_check_sound",
            "by rw(k0_batch_eqb_refl(k))",
            "by rw(sym<Bool>(sym<Bool>(k0_batch_eqb_refl(k))))",
        ),
        (
            "k0_weaken",
            "under(|z: K0Expr| k0_lift(z, 1, cut), eq)",
            "under(|z: K0Expr| k0_lift(z, 1, cut), flip(flip(eq)))",
        ),
        (
            "k0_substitution",
            "Zero => sameLe(extra)",
            "Zero => below(extra, extra, extra, sameLe(extra), sameLe(extra))",
        ),
        (
            "k0_subst_cong",
            "boundR(maxN(a, b), c) }",
            "below(c, k0_v_max3(a, b, c), k0_v_max3(a, b, c), boundR(maxN(a, b), c), sameLe(k0_v_max3(a, b, c))) }",
        ),
        (
            "k0_inversion",
            "h.witness, e, ty, h.proof)",
            "h.witness, e, ty, k0_valid_mono(env, h.witness, h.witness, sameLe(h.witness), ctx, JHasType(e, ty), h.proof))",
        ),
        (
            "k0_fund_main",
            "boundL(hwf.witness, hok.witness)",
            "below(hwf.witness, n, n, boundL(hwf.witness, hok.witness), sameLe(n))",
        ),
        ("k0_uniqueness", "hIs, eq)", "hIs, flip(flip(eq)))"),
        ("entry", "k0_spec_arena_decode_id_nat", "Refl()"),
        (
            "k0_scope",
            "onlyZero(k0_loose_bvars(e), k0_has_type_loose_bvars(env, Nil, e, t, h))",
            "onlyZero(k0_loose_bvars(e), below(k0_loose_bvars(e), 0, 0, k0_has_type_loose_bvars(env, Nil, e, t, h), sameLe(0)))",
        ),
        (
            "rules",
            "k0_decode_arena_node(3, idNodes, 2) == Some(K0Lam(K0Nat, K0Var(0))) { Refl() }",
            "k0_decode_arena_node(3, idNodes, 2) == Some(K0Lam(K0Nat, K0Var(0))) { let p: K0Nat == K0Nat = Refl(); cong_fn<K0Expr, Option<K0Expr>>(|x: K0Expr| Some(K0Lam(x, K0Var(0))), p) }",
        ),
        (
            "environment",
            "sameLe(len(env))",
            "below(len(env), len(env), len(env), sameLe(len(env)), sameLe(len(env)))",
        ),
        (
            "spines",
            "k0_sa_cancel(e, v, 0)",
            "flip(flip(k0_sa_cancel(e, v, 0)))",
        ),
        (
            "k0_lift",
            "k0_lift_subst_at(e, v, c, 0)",
            "flip(flip(k0_lift_subst_at(e, v, c, 0)))",
        ),
        (
            "k0_subst",
            "k0_sa_comp(e, a, v, c, 0)",
            "flip(flip(k0_sa_comp(e, a, v, c, 0)))",
        ),
        (
            "k0_spec",
            "below(a, maxN(a, b), d, boundL(a, b), h)",
            "below(a, d, d, below(a, maxN(a, b), d, boundL(a, b), h), sameLe(d))",
        ),
        (
            "k0_batch",
            "cong_fn<K0Expr, K0Expr>(k, h)",
            "sym<K0Expr>(sym<K0Expr>(cong_fn<K0Expr, K0Expr>(k, h)))",
        ),
        (
            "k0_exec",
            "K0Reduces::mk(1, RedRefl(Refl()))",
            "let h: e == e = Refl(); K0Reduces::mk(1, RedRefl(flip(h)))",
        ),
        ("judgments", "Derivation::mk(1, cw)", "Derivation::mk(1 + 0, cw)"),
        (
            "k0_primitive_levels",
            "let bound = sameLe(l);",
            "let bound = below(l, l, l, sameLe(l), sameLe(l));",
        ),
    ];
    assert_eq!(edits.len(), count as usize);
    let run_edit = |dir: &Path, (name, before, after): (&str, &str, &str)| {
        let path = dir.join(format!("{name}.hthr"));
        let src = fs::read_to_string(&path).unwrap();
        assert_eq!(src.matches(before).count(), 1);
        fs::write(path, src.replace(before, after)).unwrap();

        let row = phase(dir, name);
        assert_eq!(row[4..], cold[4..]);
        if all {
            eprintln!("verified opaque edit in {name}");
        }
        row
    };
    let wire = dir.parent().unwrap().join("entry.k1w");
    let (edit, replay) = if all {
        // Each worker starts with its own warm cache and proof snapshots.
        // Within a worker each change is compared to the preceding build.
        // The cold project stays as it is, so check it at the same time.
        std::thread::scope(|scope| {
            scope.spawn(|| phase(dir, "verify"));
            let replay = scope.spawn(|| phase(&wire, "replay"));
            let mut workers = Vec::new();
            for (i, group) in edits.chunks(edits.len().div_ceil(4)).enumerate() {
                let copy = dir.with_file_name(format!("edits-{i}"));
                copy_tree(dir, &copy);
                let run = &run_edit;
                workers.push(scope.spawn(move || {
                    let mut lift = None;
                    for &change in group {
                        let row = run(&copy, change);
                        if change.0 == "k0_lift" {
                            lift = Some(row);
                        }
                    }
                    phase(&copy, "verify-edits");
                    lift
                }));
            }
            let edit = workers
                .into_iter()
                .filter_map(|w| w.join().unwrap())
                .collect::<Vec<_>>()
                .pop()
                .unwrap();
            (edit, replay.join().unwrap())
        })
    } else {
        phase(dir, "verify");
        let lift = edits.into_iter().find(|e| e.0 == "k0_lift").unwrap();
        (run_edit(dir, lift), phase(&wire, "replay"))
    };
    assert_eq!(cold[4], replay[3]);
    let mut row = [0; 15];
    for (i, stats) in [&cold, &warm, &edit].into_iter().enumerate() {
        row[4 * i..4 * i + 4].copy_from_slice(&stats[..4]);
    }
    row[12..].copy_from_slice(&replay[..3]);
    eprintln!("{} slots, {count} modules, {row:?}", cold[4]);
    row
}
fn run() {
    let args: Vec<_> = env::args_os().collect();
    if args[1] == "--phase" {
        let dir = Path::new(&args[2]);
        let name = args[3].to_str().unwrap();
        return match name {
            "replay" => replay(dir),
            "verify" => verify(dir, true),
            "verify-edits" => verify(dir, false),
            _ => build(dir, name),
        };
    }
    let root = Path::new(&args[1]);
    let work = Path::new(&args[2]);
    sample(root, &work.join("warmup"), true);
    if args[3] == "bench" {
        let mut columns: [Vec<u128>; 15] = std::array::from_fn(|_| vec![]);
        for i in 1..=5 {
            let row = sample(root, &work.join(i.to_string()), false);

            for (col, x) in columns.iter_mut().zip(row) {
                col.push(x)
            }
        }
        let medians = columns.map(|mut v| {
            v.sort_unstable();
            v[2]
        });
        eprintln!(
            "median cold/warm/edit [ns, VmHWM KiB, k1s B, k1r B], replay [ns, VmHWM KiB, k1w B] {medians:?}"
        );
    }
}
fn main() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}
