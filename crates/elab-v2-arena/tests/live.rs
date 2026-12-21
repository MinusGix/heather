#![forbid(unsafe_code)]

use heather_elab_v2_arena::{Checked, Module, TacticProducer, tac_host::TacHost};
use heather_k1::{Decl, Expr, Node::*, wire};
use heather_k1_tactics::live::{Procedure::*, TacRunner};
use heather_syntax_v2::parse_file;
use std::{fs, path::Path, time::Instant};

#[path = "../../k1-modules/src/files.rs"]
mod files;

type Fixture<'a> = (Option<&'a str>, &'a [&'a str]);

const BOOL: Fixture = (Some("std/tactic/sat/bool_taut.hthr"), &[]);
const LRAT_INPUT: &str = "
    fn clauses -> List<List<Nat>> { Cons(Cons(0, Nil), Cons(Cons(1, Nil), Nil)) }
    fn broken -> List<Step> { Cons(MkStep(3, Nil, Cons(1, Nil)), Nil) }
    fn trace -> List<Step> { Cons(MkStep(3, Nil, Cons(1, Cons(2, Nil))), Nil) }
";
const LRAT: Fixture = (Some("std/tactic/sat/lrat.hthr"), &[LRAT_INPUT]);
const CD: Fixture = (Some("std/tactic/sat/cdcl_bool.hthr"), &[
    LRAT_INPUT,
    "fn satcs -> List<List<Nat>> { [[0]] }
     fn valid -> Bool {
        match cd_search(satcs, 1, 3) {
            CDModel(s) => all_true(satcs, cd_valuation(s)),
            CDContinue(_) => False, CDUnsat(_) => False, CDLimit(_) => False, CDError => False,
        }
     }",
]);
const CUT: Fixture = (Some("std/tactic/arith/cutsat/diag.hthr"), &[
    heather_k1_tactics::live::CUTSAT_CONSTANT_EQ,
    "fn database -> NatMap<CAtom> {
        let x := IAtom(0);
        db_of_list([CLe(to_poly(x)), CLe(to_poly(ISub(IConst(OfNat(1)), x)))], 0, vacant())
     }
     fn cert(k: Nat) -> CProof { PStep(SCombLe(2, 1, 0, k, 1), PFalseLe(2)) }
     fn hyps -> List<HypEntry> { [MkHypEntry(CDvd(4, MkCPoly(Nil, OfNat(4))), [154], [0])] }
     fn snap -> EngineSnapInfo { MkEngineSnapInfo(Nil, |i: Nat| EngineGlobal(2, Nil), |i: Nat| Nil) }
     fn solvers -> Solvers { MkSolvers(|n: Nat, ws: List<Nat>| CSUnsat(2, 0, 0, Nil),
        |fuel: Nat, budget: Nat, rows: List<Row>, next: Nat| Unknown(Nil)) }
     fn atoms -> List<AtomEntry> { [MkAtomEntry(0, Some(0), None, 2)] }
     fn model -> List<Pair<Nat, Int>> { Nil }
fn nat_list_eq(xs, ys: List<Nat>) -> Bool {
    match xs generalizing (ys) {
        Nil => match ys { Nil => True, Cons(_, _) => False },
        Cons(a, ar) with (ih) => match ys {
            Nil => False,
            Cons(b, br) => match same(a, b) { True => ih(br), False => False },
        },
    }
}
     fn wrapped(result: Pair<List<Nat>, List<ModelNote>>) -> Bool {
        match result.snd {
            Nil => False,
            Cons(note, rest) => both(nat_list_eq(note.label, concat([text_differential(), [50], text_close_both()])),
                member(note.detail, 59))
        }
     }",
]);
const CONFLICT: &str =
    "(v: Nat -> Bool): all_true(clauses,v) == False = by live_cdcl(clauses,1,3,v);";
const CERT: &str = "(): check_proof(database,cert(1)) == True = by live_cut(database,cert(1));";

#[test]
fn cdcl() {
    let (mut m, mut batch) = setup(CD);
    reject(
        &mut m,
        &format!("theorem bad{CONFLICT}").replace(",1,3,", ",1,0,"),
        "CDCL failed",
    );
    reject(
        &mut m,
        "theorem bad(v: Nat -> Bool): all_true(clauses,v) == False = by lrat(clauses,broken,v);",
        "returned false",
    );
    extend(&mut m, &mut batch, &format!("theorem conflict{CONFLICT}"));
    extend(
        &mut m,
        &mut batch,
        "theorem validated(): valid == True = by live_cdcl(satcs,1,3);",
    );
    replay(&m, &batch);
}

#[test]
fn corrupt_cdcl_log() {
    let (mut m, _) = setup_with(CD, |src| {
        let corrupt = src.replace("MkStep(id, c, hs)", "MkStep(id, c, Nil)");
        assert_ne!(src, corrupt);
        corrupt
    });
    reject(&mut m, &format!("theorem bad{CONFLICT}"), "returned false");
}

#[test]
fn cutsat() {
    let (mut m, mut batch) = setup(CUT);
    reject(
        &mut m,
        &format!("theorem bad{CERT}").replace("cert(1)", "cert(0)"),
        "returned false",
    );
    reject(
        &mut m,
        "theorem bad(): OfNat(0) == OfNat(0) -> Empty = by live_cut(OfNat(0));",
        "returned false",
    );
    extend(
        &mut m,
        &mut batch,
        "theorem nonzero(): NegSucc(4) == OfNat(0) -> Empty = by live_cut(NegSucc(4));",
    );
    extend(&mut m, &mut batch, &format!("theorem checked{CERT}"));
    extend(
        &mut m,
        &mut batch,
        "theorem wrap(): wrapped(cs_diagnose_sat(solvers,snap,atoms,hyps,model)) == True =
        by live_cut(solvers,snap,atoms,hyps,model,wrapped);",
    );
    replay(&m, &batch);
}

const SEARCH: Fixture = (Some("std/tactic/core/proof_context.hthr"), &[
    "
    fn attempt(i: Nat) -> Tac<Bool> {
        Ask<Bool>(MatchConclusion(i, 0), |o: Option<TypedSlots>| match o {
            None => Pure(False), Some(_) => Pure(True),
        })
    }
    fn candidates -> Tac<Bool> { any_matches(Cons(0, Cons(1, Nil)), attempt) }
",
]);
const RING: Fixture = (None, &[include_str!("../src/ring.hthr")]);

const DIST: &str =
    "(a,b,c: Bool): both(a,either(b,c)) == either(both(a,b),both(a,c)) = by bool_taut(a,b,c);";
const XOR: &str =
    "(a,b,c,d: Bool): xor(xor(xor(a,b),c),d) == xor(a,xor(b,xor(c,d))) = by bool_taut(a,b,c,d);";
const UNSAT: &str = "(v: Nat -> Bool): all_true(clauses,v) == False = by lrat(clauses,trace,v);";
const POLY: &str = "(x,y,z: Nat): mul(x,add(y,z)) == add(mul(x,z),mul(x,y)) = by live_ring;";
const BACKTRACK: &str =
    "(x,y: Nat, wrong: x == x, right: x == y): x == y = by search(wrong,right);";

fn install(m: &mut Module, steps: usize, fuel: u64) {
    for (name, procedure) in [
        ("bool_taut", BoolTaut),
        ("lrat", Lrat),
        ("live_cdcl", Cdcl),
        ("live_cut", CutSat),
        ("live_ring", Ring),
        ("search", Search("candidates")),
        ("reflect_close", Apply("copyProof")),
    ] {
        m.register_producer(TacRunner {
            name,
            procedure,
            steps,
            fuel,
        });
    }
}

fn extend(m: &mut Module, batch: &mut Vec<Checked>, src: &str) {
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    m.extend_with(&ast, |d| batch.push(d))
        .unwrap_or_else(|e| panic!("{e:?} at {}", &src[e.span]));
}

fn setup(fixture: Fixture<'_>) -> (Module, Vec<Checked>) {
    setup_with(fixture, std::convert::identity)
}

fn setup_with(
    (entry, snippets): Fixture<'_>,
    edit: impl FnOnce(String) -> String,
) -> (Module, Vec<Checked>) {
    setup_sources((entry, snippets), edit, std::convert::identity)
}

fn setup_sources(
    (entry, snippets): Fixture<'_>,
    edit: impl FnOnce(String) -> String,
    transform: impl Fn(String) -> String,
) -> (Module, Vec<Checked>) {
    let mut m = Module::default();
    let mut batch = vec![];
    let check = |src: &str| {
        assert!(!src.split(|c: char| !c.is_alphanumeric() && c != '_').any(|w| w == "sorry"));
    };
    if let Some(path) = entry {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
        let entry = root.join(path);
        let src = edit(fs::read_to_string(&entry).unwrap());
        for file in files::discover(&entry, Some(&root), src).unwrap() {
            check(&file.text);
            // Keep the producer name free.
            let src = transform(file.text.replace("fn bool_taut(", "fn imported_bool_taut("));
            let mut ast = parse_file(&src);
            assert!(ast.errors.is_empty(), "{}", file.name);
            ast.roots.drain(..file.imports.len());
            m.extend_with(&ast, |d| batch.push(d))
                .unwrap_or_else(|e| panic!("{}: {e:?} at {}", file.name, &src.as_str()[e.span]));
        }
    }
    for src in snippets {
        check(src);
        extend(&mut m, &mut batch, src);
    }
    install(&mut m, 256, 10_000_000);
    (m, batch)
}

fn replay(m: &Module, batch: &[Checked]) {
    let decls = m.reference_batch(0, batch).unwrap();
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    assert_eq!(
        wire::replay(&bytes, wire::Limits::default()).unwrap().len(),
        m.len()
    );
}

fn reject(m: &mut Module, src: &str, message: &str) {
    let before = (m.len(), m.arena().nodes().len());
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let err = m.extend_with(&ast, |_| panic!("published")).unwrap_err();
    assert!(err.message.contains(message), "{err:?}");
    assert_eq!((m.len(), m.arena().nodes().len()), before);
    assert_eq!(m.lookup("bad"), None);
}

#[test]
fn truth_tables() {
    let (mut m, mut batch) = setup(BOOL);
    reject(
        &mut m,
        "theorem bad(a,b: Bool): both(a,b) == either(a,b) = by bool_taut(a,b);",
        "returned false",
    );
    extend(
        &mut m,
        &mut batch,
        &format!("theorem dist{DIST} theorem assoc{XOR}"),
    );
    replay(&m, &batch);
}

#[test]
fn refutation() {
    let (mut m, mut batch) = setup(LRAT);
    reject(
        &mut m,
        &format!("theorem bad{UNSAT}").replace("trace", "broken"),
        "returned false",
    );
    extend(&mut m, &mut batch, &format!("theorem unsat{UNSAT}"));
    replay(&m, &batch);
}

#[test]
fn polynomial() {
    let (mut m, mut batch) = setup(RING);
    extend(&mut m, &mut batch, &format!("theorem poly{POLY}"));
    replay(&m, &batch);
}

#[test]
fn proof_context() {
    let (mut m, mut batch) = setup(SEARCH);
    extend(&mut m, &mut batch, &format!("theorem backtrack{BACKTRACK}"));
    replay(&m, &batch);
}

#[test]
fn quotation() {
    let (mut m, mut batch) = setup((None, &["theorem copyProof(x,y: Nat, p: x == y): x == y = p;"]));
    reject(
        &mut m,
        "theorem bad(x,y: Nat,p: x == y): y == x = by reflect_close(x,y,p);",
        "live tactic",
    );
    reject(
        &mut m,
        "theorem bad(x,y: Nat): x == y = by reflect_close(x,y,x);",
        "live tactic",
    );
    extend(
        &mut m,
        &mut batch,
        "theorem copied(x,y: Nat,p: x == y): x == y = by reflect_close(x,y,p);",
    );
    replay(&m, &batch);
}

struct Bug(&'static str);
impl TacticProducer for Bug {
    fn name(&self) -> &str {
        "bug"
    }
    fn run(&self, host: &mut TacHost<'_>, args: &[Expr]) -> Result<Expr, String> {
        if host.get(0).is_some() {
            return Err("hole leaked".into());
        }
        let p = args[0].clone();
        match self.0 {
            "wrong" => Ok(Zero.expr()),
            "scope" => Ok(Var(u32::MAX).expr()),
            "different" => Ok(Refl(Nat.expr(), Zero.expr()).expr()),
            "axiom" => Ok(Const(host.global("assume").unwrap(), vec![]).expr()),
            "panic" => {
                assert!(host.assign(0, p));
                panic!("producer failure")
            }
            "mutation" => {
                host.quote(p).unwrap();
                assert!(host.assign(0, Zero.expr()));
                Ok(host.get(0).unwrap().clone())
            }
            "exhaust" => {
                for _ in 0..65 {
                    let mark = host.mark();
                    let _ = host.snapshot(1, 1);
                    host.restore(mark);
                }
                Ok(p)
            }
            _ => Ok(p),
        }
    }
}

#[test]
fn hostile_producers() {
    let (mut m, mut batch) = setup((None, &[]));
    let src = "theorem bad(x,y: Nat,p: x == y): x == y = by bug(p);";
    for (attack, error) in [
        ("wrong", "K1 rejected"),
        ("different", "K1 rejected"),
        ("scope", "K1 rejected"),
        ("mutation", "K1 rejected"),
        ("panic", "panicked"),
        ("exhaust", "exhausted"),
    ] {
        m.register_producer(Bug(attack));
        reject(&mut m, src, error);
    }
    m.register_producer(Bug("ok"));
    extend(&mut m, &mut batch, src);
    replay(&m, &batch);

    let (mut m, _) = setup((None, &["axiom assume: 1 == 2;"]));
    m.register_producer(Bug("axiom"));
    reject(
        &mut m,
        "theorem bad(p: 1 == 1): 1 == 2 = by bug(p);",
        "axiom-free",
    );
}

#[test]
fn bounded_evaluation() {
    let (mut m, mut batch) = setup(SEARCH);
    let src = format!("theorem bad{BACKTRACK}");
    install(&mut m, 7, 10_000_000);
    reject(&mut m, &src, "steps exhausted");
    install(&mut m, 256, 0);
    reject(&mut m, &src, "Fuel");
    install(&mut m, 256, 10_000_000);
    reject(
        &mut m,
        &src.replace("wrong,right", "wrong,wrong"),
        "search failed",
    );
    extend(&mut m, &mut batch, &src);
    replay(&m, &batch);
}

/// cargo test --release -p heather-elab-v2-arena --test live latency -- --ignored --nocapture
#[test]
#[ignore = "release latency benchmark"]
fn latency() {
    for (name, files, goal) in [
        ("bool_taut", BOOL, DIST),
        ("lrat", LRAT, UNSAT),
        ("ring", RING, POLY),
        ("search", SEARCH, BACKTRACK),
        ("CDCL", CD, CONFLICT),
        ("CutSat", CUT, CERT),
    ] {
        let mut samples = [Vec::new(), Vec::new()];
        for i in 0..31 {
            let (mut m, mut batch) = setup(files);
            for (j, sample) in samples.iter_mut().enumerate() {
                let src = format!("theorem measured{j}{goal}");
                let ast = parse_file(&src);
                let start = Instant::now();
                m.extend_with(&ast, |d| batch.push(d)).unwrap();
                let ns = start.elapsed().as_nanos();
                if i == 0 {
                    replay(&m, &batch);
                } else {
                    sample.push(ns);
                }
            }
        }
        for (label, mut samples) in ["cold", "warm"].into_iter().zip(samples) {
            samples.sort_unstable();
            println!(
                "{name} {label}: n=30 median={} ns p95={} ns",
                (samples[14] + samples[15]) / 2,
                samples[28]
            );
        }
    }
}

const V2: Fixture = (Some("std/tactic/core/reflect_kit.hthr"), &[
    heather_k1_tactics::live::REQUESTS_V2,
    "fn ident<T>(x: T) -> T { x }
     theorem sealed(x: Nat): x == x = Refl();",
]);

fn script(
    m: &mut Module,
    batch: &mut Vec<Checked>,
    name: &'static str,
    asks: &[(&str, &str)],
    result: &str,
) {
    let mut body = format!("Pure<Expr>({result})");
    for (req, param) in asks.iter().rev() {
        body = format!("Ask<Expr>({req}, |{param}| {body})");
    }
    extend(m, batch, &format!("fn {name} -> Tac<Expr> {{ {body} }}"));
    m.register_producer(TacRunner {
        name: "script",
        procedure: Program(name),
        steps: 512,
        fuel: 10_000_000,
    });
}

#[test]
fn scoped_protocol() {
    let (mut m, mut batch) = setup(V2);
    let goal = "(x: Nat, p: x == x): x == x = by script(p,ident(x),sealed);";
    script(
        &mut m,
        &mut batch,
        "inspect_goal",
        &[
            ("Snapshot([2],8,16)", "s: SnapInfo"),
            ("View(2)", "v: Head"),
            ("Spine(2)", "sp: SpineInfo"),
            ("Whnf(2)", "w: Option<Nat>"),
            ("Unfold(2)", "u: Option<Nat>"),
            ("Unfold(3)", "opaque: Option<Nat>"),
            ("Infer(Hd(1))", "ty: Option<Nat>"),
            ("Defeq(Hd(0),Hd(unwrap(ty,1)))", "eq: Bool"),
        ],
        "match opaque { Some(_) => Blank, None => match v {
        HGlobal(n, xs) => match two_args(args_of(s,s.target)) {
            None => Blank, Some(pair) => choose(both(eq,same(pair.fst,pair.snd)),Hd(1),Blank)
        }, HPi => Blank, HOther => Blank } }",
    );
    extend(&mut m, &mut batch, &format!("theorem inspection{goal}"));
    script(
        &mut m,
        &mut batch,
        "inspect_reductions",
        &[
            ("Whnf(2)", "w: Option<Nat>"),
            ("Unfold(2)", "u: Option<Nat>"),
            ("Spine(2)", "sp: SpineInfo"),
            ("Defeq(Hd(unwrap(w,1)),Hd(unwrap(u,1)))", "eq: Bool"),
        ],
        "match w { None => Blank, Some(i) => choose(both(eq,same(len(sp.args),2)),Hd(1),Blank) }",
    );
    extend(&mut m, &mut batch, &format!("theorem reductions{goal}"));
    script(
        &mut m,
        &mut batch,
        "transactions",
        &[
            ("Mark", "outer: Nat"),
            ("Open(0)", "a: Nat"),
            ("Focus(a)", "ta: Nat"),
            ("Mark", "inner: Nat"),
            ("Assign(Hd(1))", "ok: Bool"),
            ("Open(ta)", "b: Nat"),
            ("Focus(b)", "tb: Nat"),
            ("Assign(Hd(1))", "done: Bool"),
            ("Restore(inner)", "r: Bool"),
            ("Assign(Hd(1))", "again: Bool"),
            ("Solution(a)", "q: Expr"),
            ("Restore(outer)", "rr: Bool"),
            ("Assign(q)", "finalOk: Bool"),
            ("Solution(0)", "proof: Expr"),
        ],
        "proof",
    );
    extend(&mut m, &mut batch, &format!("theorem nested{goal}"));
    let id = m.lookup("ident").unwrap();
    script(
        &mut m,
        &mut batch,
        "quote_global",
        &[],
        &format!("App(App(Global({id}),Blank),Hd(1))"),
    );
    extend(&mut m, &mut batch, &format!("theorem quoted{goal}"));
    script(
        &mut m,
        &mut batch,
        "equation_quote",
        &[
            ("AsType(Equation(Hd(1),Hd(1)))", "v: Option<Nat>"),
            ("Defeq(Hd(unwrap(v,1)),Hd(0))", "ok: Bool"),
        ],
        "choose(ok,Hd(2),Blank)",
    );
    extend(
        &mut m,
        &mut batch,
        "theorem quoted_equation(x: Nat,p: x == x): x == x = by script(x,p);",
    );
    script(
        &mut m,
        &mut batch,
        "lambda_quote",
        &[("OpenBinder(0)", "o: Option<Opened>")],
        "match o { None => Blank, Some(b) => LamExpr(b.local.id,Hd(b.local.id)) }",
    );
    extend(
        &mut m,
        &mut batch,
        "theorem identity(): Nat -> Nat = by script;",
    );
    replay(&m, &batch);
}

#[test]
fn hostile_protocol() {
    let (mut m, mut batch) = setup(V2);
    let goal = "theorem bad(x,y: Nat, p: x == y): x == y = by script(p,x,y);";
    for (name, req, param, error) in [
        (
            "overflow",
            "Snapshot(Nil,4,1)",
            "s: SnapInfo",
            "snapshot budget",
        ),
        (
            "deep",
            "Snapshot(Nil,0,32)",
            "s: SnapInfo",
            "snapshot depth",
        ),
        (
            "invalidRoot",
            "Snapshot([999],4,32)",
            "s: SnapInfo",
            "out-of-scope",
        ),
        ("badView", "View(999)", "v: Head", "out-of-scope"),
        ("badSpine", "Spine(999)", "sp: SpineInfo", "out-of-scope"),
        ("badWhnf", "Whnf(999)", "w: Option<Nat>", "out-of-scope"),
        ("badUnfold", "Unfold(999)", "u: Option<Nat>", "out-of-scope"),
        (
            "badInfer",
            "Infer(Hd(999))",
            "t: Option<Nat>",
            "out-of-scope",
        ),
        ("badOpen", "Open(2)", "n: Nat", "invalid target"),
        ("badFocus", "Focus(99)", "t: Nat", "unknown subgoal"),
        ("badRestore", "Restore(0)", "b: Bool", "invalid mark"),
        ("unfinished", "Open(0)", "n: Nat", "unsolved subgoal"),
    ] {
        script(&mut m, &mut batch, name, &[(req, param)], "Hd(1)");
        reject(&mut m, goal, error);
    }
    script(
        &mut m,
        &mut batch,
        "stale",
        &[
            ("Mark", "m: Nat"),
            ("Open(0)", "g: Nat"),
            ("Restore(m)", "r: Bool"),
            ("Open(0)", "h: Nat"),
            ("Focus(g)", "t: Nat"),
        ],
        "Hd(1)",
    );
    reject(&mut m, goal, "unknown subgoal");
    script(
        &mut m,
        &mut batch,
        "consumed",
        &[
            ("Mark", "m: Nat"),
            ("Restore(m)", "r: Bool"),
            ("Restore(m)", "rr: Bool"),
        ],
        "Hd(1)",
    );
    reject(&mut m, goal, "invalid mark");
    script(
        &mut m,
        &mut batch,
        "badAssign",
        &[("Assign(Hd(2))", "ok: Bool"), ("Solution(0)", "q: Expr")],
        "q",
    );
    reject(&mut m, goal, "missing solution");
    script(
        &mut m,
        &mut batch,
        "doubleWrite",
        &[("Assign(Hd(1))", "a: Bool"), ("Assign(Hd(1))", "b: Bool")],
        "Hd(1)",
    );
    reject(&mut m, goal, "already assigned");
    script(
        &mut m,
        &mut batch,
        "forged",
        &[("Defeq(Hd(2),Hd(3))", "b: Bool")],
        "choose(b,Hd(1),Blank)",
    );
    reject(&mut m, goal, "incomplete quotation");
    script(
        &mut m,
        &mut batch,
        "escape",
        &[("OpenBinder(0)", "o: Option<Opened>")],
        "match o { None => Blank, Some(b) => Hd(b.local.id) }",
    );
    reject(
        &mut m,
        "theorem bad(): Nat -> Nat = by script;",
        "out-of-scope",
    );
    for (name, q, error) in [
        ("bogus", "Global(999999)", "Unknown"),
        ("unbound", "Hd(999999)", "out-of-scope"),
        ("wrongType", "Hd(2)", "Mismatch"),
        ("tamper", "App(Hd(1),Hd(2))", "live tactic"),
    ] {
        script(&mut m, &mut batch, name, &[], q);
        reject(&mut m, goal, error);
    }
    replay(&m, &batch);
}

#[test]
fn scoped_axioms() {
    let (mut m, mut batch) = setup((None, &["axiom assume: 1 == 2; theorem indirect(): 1 == 2 = assume;"]));
    m.register_producer(Bug("ok"));
    extend(
        &mut m,
        &mut batch,
        "theorem safe(x: Nat,p: x == x): x == x = by bug(p);",
    );
    reject(
        &mut m,
        "theorem bad(): 1 == 2 = by bug(indirect);",
        "axiom-free",
    );
    reject(
        &mut m,
        "theorem bad(): 1 == 2 = by bug(assume);",
        "axiom-free",
    );

    let (mut m, mut batch) = setup(V2);
    m.register_producer(Bug("ok"));
    extend(
        &mut m,
        &mut batch,
        "theorem safe(x: Nat,p: x == x): x == x = by bug(p);",
    );
    extend(
        &mut m,
        &mut batch,
        "axiom late: 1 == 2; theorem hidden(): 1 == 2 = late;",
    );
    reject(
        &mut m,
        "theorem bad(): 1 == 2 = by bug(hidden);",
        "axiom-free",
    );
    let hidden = m.lookup("hidden").unwrap();
    script(
        &mut m,
        &mut batch,
        "axiomQuote",
        &[],
        &format!("Global({hidden})"),
    );
    reject(&mut m, "theorem bad(): 1 == 2 = by script;", "axiom-free");
}

#[test]
fn lowercase_bool_taut() {
    let (mut m, mut batch) = setup_sources(BOOL, std::convert::identity, |src| {
        src.replace("False", "false").replace("True", "true")
    });
    extend(&mut m, &mut batch, &format!("theorem lowercase{DIST}"));
    replay(&m, &batch);
}
