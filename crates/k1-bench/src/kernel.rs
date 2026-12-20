use super::{Instant, Row, Suite, black_box};
use heather_k1::{CoIndDecl, Decl, Env, Expr, FieldDecl, LevelExpr, Node::*, wire};

const FUEL: u64 = 10_000_000;

fn constant(id: u32) -> Expr {
    Const(id, vec![]).expr()
}

pub fn rss_kib() -> Option<usize> {
    memory_kib("VmRSS:")
}
pub fn memory_kib(field: &str) -> Option<usize> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    status
        .lines()
        .find_map(|l| l.strip_prefix(field))?
        .split_whitespace()
        .next()?
        .parse()
        .ok()
}

fn prefix(s: &mut Suite) {
    // One continuous prefix. Report each non-overlapping interval
    // normalized to 1000 adds, including Vec growth but excluding RSS IO.
    let mut env = Env::default();
    let decl = Decl::Axiom {
        univ_params: 0,
        ty: Nat.expr(),
    };
    for end in [1000, 10000, 100000, 1000000] {
        if end == 1000000 && !s.million {
            break;
        }
        let count = end - env.len();
        let start = Instant::now();
        for _ in 0..count {
            env.add(black_box(&decl), FUEL).unwrap();
        }
        let us = start.elapsed().as_secs_f64() * 1e9 / count as f64;
        assert_eq!(env.len(), end);
        s.rows.push(Row {
            name: "append",
            size: end,
            us,
            decls: 1000,
            rss_kib: rss_kib(),
            ..Row::default()
        });
    }
    black_box(env);
}

fn spine(s: &mut Suite, n: usize) {
    let mut env = Env::default();
    let ty = (0..n).fold(Nat.expr(), |t, _| Pi(Nat.expr(), t).expr());
    env.add(&Decl::Axiom { univ_params: 0, ty }, FUEL).unwrap();
    let a = constant(0).apps(vec![Zero.expr(); n]);
    let b = constant(0).apps(vec![NatLit(0).expr(); n]);
    // Public def_eq also infers and checks the operands.
    s.bench("spine.def_eq", n, || {
        assert!(env.def_eq(0, black_box(&a), &b, FUEL).unwrap())
    });
}

fn levels(s: &mut Suite, n: usize) {
    let args: Vec<_> = (0..n as u16).rev().map(LevelExpr::param).collect();
    let level = args.iter().fold(LevelExpr::zero(), |l, p| l.max(p));
    let subst = || level.subst(black_box(&args)).unwrap();
    assert_eq!(subst(), level);
    s.bench("level.subst", n, subst);
}

pub(super) fn definitions(n: usize) -> Vec<Decl> {
    (0..n)
        .map(|i| Decl::Def {
            univ_params: 0,
            ty: Nat.expr(),
            body: if i == 0 {
                Zero.expr()
            } else {
                Succ(constant((i - 1) as u32)).expr()
            },
            reducible: true,
        })
        .collect()
}

fn roundtrip(s: &mut Suite) {
    let decls = definitions(128);
    let bytes = wire::encode(&decls).unwrap();
    assert_eq!(wire::decode(&bytes).unwrap(), decls);
    // replay decodes internally, so each round trip parses the bytes once.
    let row = s.bench("wire.roundtrip", decls.len(), || {
        let bytes = wire::encode(black_box(&decls)).unwrap();
        let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
        assert_eq!(env.len(), decls.len());
    });
    row.bytes = bytes.len();
    row.decls = decls.len();
}

fn observe(s: &mut Suite, n: usize) {
    let mut env = Env::default();
    let stream = CoIndDecl {
        univ_params: 0,
        params: vec![],
        indices: vec![],
        sort: LevelExpr::zero(),
        fields: vec![
            FieldDecl::Plain(Nat.expr()),
            FieldDecl::Rec {
                member: 0,
                tele: vec![],
                indices: vec![],
            },
        ],
    };
    let base = env.add(&Decl::CoInd(stream), FUEL).unwrap().start;
    let head = constant(base + 1);
    let tail = constant(base + 2);
    let corec = Const(base + 3, vec![LevelExpr::zero()]).expr();
    let start = corec.apps([
        Nat.expr(),
        Lam(Nat.expr(), Var(0).expr()).expr(),
        Lam(Nat.expr(), Succ(Var(0).expr()).expr()).expr(),
        Zero.expr(),
    ]);
    let term = head.app((0..n).fold(start, |t, _| tail.app(t)));
    let expected = NatLit(n as u64).expr();
    s.bench("coind.proj", n, || {
        assert!(env.def_eq(0, black_box(&term), &expected, FUEL).unwrap())
    });
}

pub fn run(s: &mut Suite) {
    for n in [16, 64, 128] {
        spine(s, n);
    }
    for n in [32, 256, 1024] {
        levels(s, n);
    }
    roundtrip(s);
    corpus_replay(s);
    for n in [16, 64] {
        observe(s, n);
    }
    prefix(s);
}

// Each corpus file has its own Const namespace. Time a batch of independent
// replays of identical bytes, excluding parsing, elaboration and encoding.
pub(super) fn corpus() -> (usize, Vec<(Vec<u8>, usize)>) {
    let sources = [
        include_str!("../../k1-corpus/corpus/c0_mini.hthr"),
        include_str!("../../k1-corpus/corpus/codata_itree.hthr"),
        include_str!("../../k1-corpus/corpus/instances.hthr"),
        include_str!("../../k1-corpus/corpus/list_option.hthr"),
        include_str!("../../k1-corpus/corpus/nat_arith.hthr"),
        include_str!("../../k1-corpus/corpus/vec_indexed.hthr"),
    ];
    let mut count = 0;
    let mut inputs = Vec::new();
    for source in sources {
        let ast = heather_syntax_v2::parse_file(source);
        assert!(ast.errors.is_empty());
        let mut module = heather_elab_v2_arena::Module::default();
        let mut decls = Vec::new();
        module.extend_with(&ast, |d| decls.push(d)).unwrap();
        let decls = module.reference_batch(0, &decls).unwrap();
        count += decls.len();
        inputs.push((wire::encode(&decls).unwrap(), module.len()));
    }
    (count, inputs)
}

fn corpus_replay(s: &mut Suite) {
    let (count, inputs) = corpus();
    for (name, arena) in [("k1.replay", false), ("k1-arena.replay", true)] {
        let row = s.bench(name, count, || {
            for (bytes, expected) in &inputs {
                let limits = wire::Limits::default();
                let entries = if arena {
                    k1_arena::replay(black_box(bytes), limits).unwrap().0
                } else {
                    wire::replay(black_box(bytes), limits).unwrap().len()
                };
                assert_eq!(entries, *expected);
            }
        });
        row.bytes = inputs.iter().map(|(bytes, _)| bytes.len()).sum();
        row.decls = count;
        row.rss_kib = rss_kib();
    }
}
