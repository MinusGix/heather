use super::{Row, kernel, modules, tactics};
use heather_elab_v2::{Module, elaborate};
use heather_k1::{Node::*, wire};
use std::{fmt::Write, fs, path::PathBuf, time::Instant};

fn record(rows: &mut Vec<Row>, name: &'static str, size: usize, decls: usize, start: Instant) {
    rows.push(Row {
        name,
        size,
        decls,
        us: start.elapsed().as_secs_f64() * 1e6,
        rss_kib: kernel::rss_kib(),
        peak_kib: kernel::memory_kib("VmHWM:"),
        ..Row::default()
    });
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
    let mut decls = Vec::with_capacity(n);
    let mut module = Module::default();
    module
        .extend_with(&heather_syntax_v2::parse_file(&src), |d| decls.push(d))
        .unwrap();
    record(rows, "math.single", n, n, start);
    rows.last_mut().unwrap().bytes = src.len();
    assert_eq!(module.env().len(), n);
    drop(module);
    drop(src);
    let bytes = wire::encode(&decls).unwrap();
    drop(decls);
    let start = Instant::now();
    // The 100k file exceeds the default million-node cap.
    let limits = wire::Limits {
        nodes: 4_000_000,
        elements: 8_000_000,
        ..Default::default()
    };
    let env = wire::replay(&bytes, limits).unwrap();
    record(rows, "math.replay", n, n, start);
    rows.last_mut().unwrap().bytes = bytes.len();
    assert_eq!(env.len(), n);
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
    let mut module = elaborate(&src).unwrap();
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
    let m = elaborate(&src).unwrap();
    let mut simp = tactics::Simp::new(m.env());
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

struct Cache(PathBuf);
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
    for (name, misses) in [("math.cold", 10), ("math.warm", 0), ("math.opaque", 1)] {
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
    assert_eq!(rows.len(), 7);
}
