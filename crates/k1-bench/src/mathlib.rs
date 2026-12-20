use super::{Row, kernel, modules};
use heather_elab_v2_arena::Module;
use heather_k1::{Decl, Node::*, wire};
use heather_k1_store as store;
use heather_k1_tactics as tactics;
use std::hint::black_box;
use std::{fmt::Write, fs, path::PathBuf, time::Instant};

fn record<'a>(
    rows: &'a mut Vec<Row>,
    name: &'static str,
    size: usize,
    decls: usize,
    start: Instant,
) -> &'a mut Row {
    rows.push(Row {
        name,
        size,
        decls,
        us: start.elapsed().as_secs_f64() * 1e6,
        rss_kib: kernel::rss_kib(),
        peak_kib: kernel::memory_kib("VmHWM:"),
        ..Row::default()
    });
    rows.last_mut().unwrap()
}

fn single(rows: &mut Vec<Row>, n: usize) {
    let mut src = String::from(
        "fn ident(implicit A: Sort, x: A) -> A { x }
        axiom merge(x: Nat, y: Nat): Nat;
        fn step0(x: Nat) -> Nat { ident(x) }
        theorem law0(x: Nat): step0(x) == x = Refl();\n",
    );
    for i in 1..n / 2 - 1 {
        let prev = i - 1;
        let parent = i / 2;
        writeln!(
            src,
            "fn step{i}(x: Nat) -> Nat {{
            match x {{ Zero => 0, Succ(k) => ident(merge(step{prev}(k), step{parent}(k))) }}
        }}
        theorem law{i}(x: Nat): ident(step{i}(x)) == step{i}(x) = Refl();"
        )
        .unwrap();
    }
    let start = Instant::now();
    let ast = heather_syntax_v2::parse_file(&src);
    let parse = record(rows, "math.parse", n, n, start);
    parse.bytes = src.len();
    let parse_us = parse.us;

    let start = Instant::now();
    let mut batch = Vec::with_capacity(n);
    let mut module = Module::default();
    module.extend_with(&ast, |d| batch.push(d)).unwrap();
    let elab_us = record(rows, "math.elab", n, n, start).us;
    let start = Instant::now();
    drop(ast);
    // Preserve the original total including AST destruction, excluding RSS sampling.
    let total = record(rows, "math.single", n, n, start);
    total.us += parse_us + elab_us;
    total.bytes = src.len();
    assert_eq!(module.len(), n);
    let start = Instant::now();
    let decls = module.reference_batch(0, &batch).unwrap();
    record(rows, "math.export", n, n, start);
    drop(batch);
    drop(module);
    drop(src);

    let start = Instant::now();
    let bytes = wire::encode(&decls).unwrap();
    record(rows, "math.encode", n, n, start).bytes = bytes.len();
    let segment = pack(&decls);
    drop(decls);
    let start = Instant::now();
    // The 100k file exceeds the default million-node cap.
    let limits = wire::Limits {
        nodes: 4_000_000,
        elements: 8_000_000,
        ..Default::default()
    };
    let env = wire::replay(&bytes, limits).unwrap();
    record(rows, "math.replay", n, n, start).bytes = bytes.len();
    assert_eq!(env.len(), n);
    drop(env);
    let start = Instant::now();
    let (count, _) = k1_arena::replay(&bytes, limits).unwrap();
    record(rows, "math.arena", n, n, start).bytes = bytes.len();
    assert_eq!(count, n);
    drop(bytes);
    reload(rows, n, &segment);
}

// Wire has no standalone expression codec. Use a one-axiom envelope for
// each expression so types and bodies can be decoded independently.
pub(super) fn pack(decls: &[Decl]) -> Vec<u8> {
    let expr = |univ_params, ty| wire::encode(&[Decl::Axiom { univ_params, ty }]).unwrap();
    let parts: Vec<_> = decls
        .iter()
        .map(|d| match d {
            Decl::Axiom { univ_params, ty } => (0, 0, expr(*univ_params, ty.clone()), vec![]),
            Decl::Def {
                univ_params,
                ty,
                body,
                reducible,
            } => (
                1,
                u16::from(*reducible),
                expr(*univ_params, ty.clone()),
                expr(*univ_params, body.clone()),
            ),
            _ => unreachable!("single generates only axioms and definitions"),
        })
        .collect();
    let entries: Vec<_> = parts
        .iter()
        .map(|&(kind, flags, ref interface, ref body)| store::Decl {
            kind,
            flags,
            interface,
            body,
        })
        .collect();
    store::encode(&entries).unwrap()
}

fn reload(rows: &mut Vec<Row>, n: usize, bytes: &[u8]) {
    let mut seed = 42u64;
    let ids: Vec<_> = (0..1000)
        .map(|_| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 32) as usize % n
        })
        .collect();
    let start = Instant::now();
    let db = store::Segment::open(black_box(bytes)).unwrap();
    record(rows, "store.open", n, n, start);
    assert_eq!(db.len(), n);
    let start = Instant::now();
    for &id in &ids {
        let d = db.get(id).unwrap();
        black_box((d.interface().unwrap(), d.body().unwrap()));
    }
    record(rows, "store.lookup", n, ids.len(), start);

    let decode = |id| {
        let d = db.get(id).unwrap();
        let ty = wire::decode(d.interface().unwrap()).unwrap();
        let body = d.body().unwrap();
        (ty, (!body.is_empty()).then(|| wire::decode(body).unwrap()))
    };
    let start = Instant::now();
    let selected: Vec<_> = ids.into_iter().map(decode).collect();
    record(rows, "store.decode1k", n, selected.len(), start);
    drop(black_box(selected));
    let start = Instant::now();
    let all: Vec<_> = (0..n).map(decode).collect();
    record(rows, "store.decodeAll", n, n, start).bytes = bytes.len();
    drop(black_box(all));
}

fn dispatch(rows: &mut Vec<Row>, n: usize) {
    let mut src = String::from("axiom Base(a: Nat, b: Nat): Sort;
        axiom Left(a: Nat, b: Nat): Sort;
        axiom Right(a: Nat, b: Nat): Sort;
        axiom Both(a: Nat, b: Nat): Sort;
        inst axiom left(implicit a: Nat, implicit b: Nat, inst d: Base(a,b)): Left(a,b);
        inst axiom right(implicit a: Nat, implicit b: Nat, inst d: Base(a,b)): Right(a,b);
        inst axiom both(implicit a: Nat, implicit b: Nat, inst l: Left(a,b), inst r: Right(a,b)): Both(a,b);
        axiom read(inst d: Both(1,1)): Nat;\n");
    for i in 1..=n {
        writeln!(src, "inst axiom base{i}(): Base(1,{i});").unwrap();
    }
    let mut module = Module::default();
    module.extend(&heather_syntax_v2::parse_file(&src)).unwrap();
    let queries: String = (0..32)
        .map(|i| format!("fn query{i}() -> Nat {{ read() }}\n"))
        .collect();
    let ast = heather_syntax_v2::parse_file(&queries);
    let start = Instant::now();
    module.extend(&ast).unwrap();
    record(rows, "math.instance", n, 32, start);
    assert!(module.lookup("query31").is_some());
}

fn rewrite(rows: &mut Vec<Row>, n: usize) {
    let mut src = String::from("fn pick(tag: Nat, x: Nat) -> Nat { x }\n");
    for i in 1..=n {
        writeln!(src, "theorem rule{i}(x: Nat): pick({i}, x) == x = Refl();").unwrap();
    }
    let (m, env) = super::frontend::replay(&src);
    let mut simp = tactics::Simp::new(&env);
    for i in 1..=n {
        simp.insert_proof(Const(m.lookup(&format!("rule{i}")).unwrap(), vec![]).expr())
            .unwrap();
    }
    let pick = Const(m.lookup("pick").unwrap(), vec![]).expr();
    let goals: Vec<_> = (1..=32)
        .map(|i| {
            let x = NatLit(i).expr();
            Id(
                Nat.expr(),
                pick.apps([NatLit(n as u64).expr(), x.clone()]),
                x,
            )
            .expr()
        })
        .collect();
    let start = Instant::now();
    for goal in goals {
        std::hint::black_box(simp.simp_eq(&goal, 8).unwrap());
        assert_eq!(simp.attempts(), n);
    }
    record(rows, "math.simp", n, 0, start);
}

pub(super) struct Cache(pub(super) PathBuf);
impl Drop for Cache {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

// Root -> eight siblings -> join. Every local chain also branches back
// to binary-tree ancestors. The join cycles through all eight exported tips.
fn project(rows: &mut Vec<Row>, n: usize) {
    let width = n / 10;
    let mut files = vec![];
    for file in 0..10 {
        let mut src = String::new();
        let mut first = file * width;
        if file == 0 {
            src.push_str("axiom combine(x: Nat, y: Nat): Nat; theorem v1: Nat = 0;\n");
            first = 2;
        } else if file == 9 {
            for j in 1..9 {
                writeln!(src, "import unit{j};").unwrap();
            }
        } else {
            src.push_str("import unit0;\n");
        }
        for i in first..(file + 1) * width {
            let prev = if i == first && (1..9).contains(&file) {
                width - 1
            } else {
                i - 1
            };
            let other = if file == 9 {
                (2 + i % 8) * width - 1
            } else {
                first + (i - first) / 2
            };
            let other = other.min(prev);
            let body = format!("combine(v{prev}, v{other})");
            if i % 4 == 1 {
                writeln!(src, "theorem v{i}: Nat = {body};").unwrap();
            } else {
                writeln!(src, "fn v{i} -> Nat {{ {body} }}").unwrap();
            }
        }
        files.push((format!("unit{file}"), src));
    }
    let dir =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!(".segments-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let cache = Cache(dir);
    let mut interface = None;
    let mut proof = None;
    for (name, misses, reference, arena) in [
        ("math.cold", 10, "math.cold.k1", "math.cold.arena"),
        ("math.warm", 0, "math.warm.k1", "math.warm.arena"),
        ("math.opaque", 1, "math.opaque.k1", "math.opaque.arena"),
    ] {
        if misses == 1 {
            files[0].1 = files[0].1.replacen("Nat = 0;", "Nat = 1;", 1);
        }
        let sources: Vec<_> = files
            .iter()
            .map(|(k, v)| (k.as_str(), v.as_str()))
            .collect();
        let start = Instant::now();
        let build = modules::build(&cache.0, &sources).unwrap();
        record(rows, name, n, misses * width, start);
        assert_eq!(build.checked.len(), misses);
        assert_eq!(
            build
                .modules
                .values()
                .map(|s| s.declarations().len())
                .sum::<usize>(),
            n
        );
        let root = build.modules["unit0"].interface();
        assert_eq!(*interface.get_or_insert(root), root);
        let hash = build.modules["unit0"].declarations()[1].proof.unwrap();
        assert_eq!(*proof.get_or_insert(hash) != hash, misses == 1);
        if misses == 1 {
            assert!(build.checked.contains("unit0"));
        }

        // Both kernels replay the same pinned snapshot without warming body caches.
        let start = Instant::now();
        build.verify_project_k1(10_000_000).unwrap();
        record(rows, reference, n, n, start);
        let start = Instant::now();
        build.verify_project_arena(10_000_000).unwrap();
        record(rows, arena, n, n, start);
        assert!(build.modules.values().all(|s| s.decoded_bodies() == 0));
    }
}

pub fn run(rows: &mut Vec<Row>, n: usize, table: usize) {
    dispatch(rows, table);
    rewrite(rows, table);
    single(rows, n);
    project(rows, n);
}

#[test]
fn small_project() {
    let mut rows = vec![];
    run(&mut rows, 100, 16);
    assert_eq!(rows.len(), 22);
    assert!(rows.iter().any(|row| row.name == "math.export" && row.decls == 100));
}
