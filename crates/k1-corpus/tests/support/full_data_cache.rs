#![forbid(unsafe_code)]

use heather_k1::wire;
use heather_k1_modules::{Build, build_file};
use std::{env, fs, path::Path, process::Command, time::Instant};

fn measure(dir: &Path) -> (Build, u128) {
    let start = Instant::now();
    let b = build_file(&dir.join("cache"), &dir.join("entry.hthr"), Some(dir)).unwrap();
    let ns = start.elapsed().as_nanos();
    b.verify_project_k1(100_000_000).unwrap();
    b.verify_project_arena(100_000_000).unwrap();
    for m in b.modules.values() {
        assert_eq!(m.load_registry().unwrap(), m.registry_delta);
    }
    (b, ns)
}

fn replay(path: &Path) {
    let bytes = fs::read(path).unwrap();
    let start = Instant::now();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    let ns = start.elapsed().as_nanos();
    assert!(
        (0..env.len() as u32)
            .all(|i| !matches!(env.decl(i).unwrap().kind, heather_k1::Kind::Axiom))
    );
    let status = fs::read_to_string("/proc/self/status").unwrap();
    let peak = status
        .lines()
        .find_map(|s| s.strip_prefix("VmHWM:"))
        .unwrap()
        .split_whitespace()
        .next()
        .unwrap();
    println!("{} {ns} {peak}", env.len());
}

fn sample(root: &Path, dir: &Path, all: bool) -> ([u128; 5], [u64; 2]) {
    fs::create_dir(dir).unwrap();
    let mut count = 0;
    for item in fs::read_dir(root).unwrap() {
        let path = item.unwrap().path();
        if path.extension().is_some_and(|s| s == "hthr") {
            fs::copy(&path, dir.join(path.file_name().unwrap())).unwrap();
            count += 1;
        }
    }
    let (cold, c) = measure(dir);
    assert_eq!(cold.modules.len(), count);
    assert_eq!(cold.checked.len(), count);
    let mut bytes = [0; 2];
    for item in fs::read_dir(dir.join("cache/segments")).unwrap() {
        let file = item.unwrap();
        let idx = match file.path().extension().and_then(|s| s.to_str()) {
            Some("k1s") => 0,
            Some("k1r") => 1,
            _ => continue,
        };
        bytes[idx] += file.metadata().unwrap().len();
    }
    assert!(bytes[0] > 0); // No registry segments without registrations.
    let (warm, w) = measure(dir);
    assert!(warm.checked.is_empty());
    let mut edit = 0;
    for (name, before, after) in [
        (
            "fintype",
            "Mem(a, enumerate(d)) { d.complete(a) }",
            "Mem(a, enumerate(d)) { keep_mem(a, d.elems, d.complete(a)) }",
        ),
        (
            "list_words",
            "== len(xs) { length_replace(xs, i, v) }",
            "== len(xs) { sym(len(xs), len(replace(xs, i, v)), sym(len(replace(xs, i, v)), len(xs), length_replace(xs, i, v))) }",
        ),
        (
            "tree",
            "tree_fold(alg, Leaf(value)) == alg.leaf(value)\n{ Refl() }",
            "tree_fold(alg, Leaf(value)) == alg.leaf(value)\n{ sym(alg.leaf(value), alg.leaf(value), Refl()) }",
        ),
        (
            "list_pointwise",
            "map_ext(xs, f, g, h)",
            "sym(map(xs, g), map(xs, f), sym(map(xs, f), map(xs, g), map_ext(xs, f, g, h)))",
        ),
        (
            "list_annotate",
            "attach(x, read(x), annotate(xs, read)) { Refl() }",
            "attach(x, read(x), annotate(xs, read)) { sym(annotate(Cons(x, xs), read), annotate(Cons(x, xs), read), Refl()) }",
        ),
        (
            "certified_lookup",
            "cong(lookup_option_payload(x), Some(x), Some(y), h)",
            "sym(y, x, sym(x, y, cong(lookup_option_payload(x), Some(x), Some(y), h)))",
        ),
        (
            "array_dense",
            "== nth(xs, twice(i)) { alternating(xs).fst(i) }",
            "== nth(xs, twice(i)) { sym(nth(xs, twice(i)), nth(array_alternate(xs), i), sym(nth(array_alternate(xs), i), nth(xs, twice(i)), alternating(xs).fst(i))) }",
        ),
        (
            "store_copy",
            "can_copy(coded()) == True { Refl() }",
            "can_copy(coded()) == True { sym(True, True, Refl()) }",
        ),
        (
            "store_graph",
            "== True { valid }",
            "== True { sym(True, check(s, k), sym(check(s, k), True, valid)) }",
        ),
        (
            "support",
            "Zero => Refl(), Succ(k) with (ih) => ih",
            "Zero => sym(True, True, Refl()), Succ(k) with (ih) => ih",
        ),
        (
            "entry",
            "conflict(same(a, b), e,",
            "conflict(same(a, b), sym(False, same(a, b), sym(same(a, b), False, e)),",
        ),
        (
            "list",
            "len(Nil<A>) == 0 { Refl() }",
            "len(Nil<A>) == 0 { sym(0, 0, Refl()) }",
        ),
        (
            "bitset",
            "count_lt(s, 0) == 0 { Refl() }",
            "count_lt(s, 0) == 0 { sym(0, 0, Refl()) }",
        ),
        (
            "sorted_vec",
            "vec_len(vec_empty()) == 0 { Refl() }",
            "vec_len(vec_empty()) == 0 { sym(0, 0, Refl()) }",
        ),
        (
            "ring_buffer",
            "ring_len(ring_new(v, c)) == 0 { Refl() }",
            "ring_len(ring_new(v, c)) == 0 { sym(0, 0, Refl()) }",
        ),
        (
            "slot_map",
            "slot_len(slot_empty<A>()) == 0 { Refl() }",
            "slot_len(slot_empty<A>()) == 0 { sym(0, 0, Refl()) }",
        ),
        (
            "swiss_table",
            "swiss_len(swiss_with_log_groups(m)) == 0 { Refl() }",
            "swiss_len(swiss_with_log_groups(m)) == 0 { sym(0, 0, Refl()) }",
        ),
        (
            "fintype_card",
            "product_length(d.elems, e.elems)",
            "sym(product_size(card(d), card(e)), card(finite_pair(d, e)), sym(card(finite_pair(d, e)), product_size(card(d), card(e)), product_length(d.elems, e.elems)))",
        ),
    ] {
        let path = dir.join(format!("{name}.hthr"));
        let src = fs::read_to_string(&path).unwrap();
        assert_eq!(src.matches(before).count(), 1);
        fs::write(path, src.replace(before, after)).unwrap();
        let (changed, p) = measure(dir);
        assert_eq!(changed.checked, [name.to_owned()].into());
        let old = &cold.modules[name];
        let new = &changed.modules[name];
        assert_eq!(old.interface(), new.interface());
        assert!(
            old.declarations()
                .iter()
                .zip(new.declarations())
                .any(|(a, b)| a.proof != b.proof)
        );
        if name == "fintype" {
            edit = p;
        }
        if all {
            eprintln!("verified opaque edit in {name}");
        }
        if !all {
            break;
        }
    }
    let out = Command::new(env::current_exe().unwrap())
        .arg("--replay")
        .arg(dir.parent().unwrap().join("entry.k1w"))
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let row = String::from_utf8(out.stdout).unwrap();
    let vals: Vec<u128> = row.split_whitespace().map(|s| s.parse().unwrap()).collect();
    let slots: usize = cold.modules.values().map(|m| m.declarations().len()).sum();
    assert_eq!(slots as u128, vals[0]);
    eprintln!(
        "slots {slots} wire globals {} bytes {bytes:?} cold/warm/edit/replay ns {c}/{w}/{edit}/{} peak KiB {}",
        vals[0], vals[1], vals[2]
    );
    ([c, w, edit, vals[1], vals[2]], bytes)
}

fn run() {
    let args: Vec<_> = env::args_os().collect();
    if args[1] == "--replay" {
        return replay(Path::new(&args[2]));
    }
    let root = Path::new(&args[1]);
    let work = Path::new(&args[2]);
    let (_, bytes) = sample(root, &work.join("warmup"), true);
    if args[3] == "bench" {
        let mut columns: [Vec<u128>; 5] = std::array::from_fn(|_| vec![]);
        for i in 1..=5 {
            let (row, sizes) = sample(root, &work.join(i.to_string()), false);
            assert_eq!(sizes, bytes);
            for (col, x) in columns.iter_mut().zip(row) {
                col.push(x)
            }
        }
        let medians = columns.map(|mut v| {
            v.sort_unstable();
            v[2]
        });
        eprintln!("median cold/warm/edit/replay ns and peak KiB {medians:?}");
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
