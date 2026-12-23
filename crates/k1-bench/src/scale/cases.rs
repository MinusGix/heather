use super::{Point, median, scratch, timed};
use crate::modules;
use heather_elab_v2_arena::Module;
use heather_syntax_v2::parse_file;
use std::fmt::Write;

pub(super) const CASES: &[(&str, usize)] = &[
    ("project.wide", 8),
    ("project.chain", 8),
    ("project.diamond", 4),
    ("project.warm", 8),
    ("project.chain-warm", 16),
    ("project.diamond-cut", 4),
    ("project.opaque", 8),
    ("project.signature", 8),
    ("project.register", 8),
    ("project.instance", 8),
    ("context", 20),
    ("context.open", 20),
    ("context.fit", 6),
    ("records", 0),
    ("classes", 0),
    ("search.hit", 4),
    ("search.miss", 4),
    ("superclass", 2),
    ("unify", 4),
    ("unify.rollback", 4),
    ("mutual", 4),
    ("indexed", 4),
    ("omega", 4),
    ("ring", 1),
    ("ring.sum", 1),
    ("simp.local", 4),
    ("rw.local", 4),
    ("simp.last", 8),
    ("simp.miss", 8),
    ("rw.last", 4),
    ("rw.miss", 4),
    ("linarith", 8),
    ("calc", 8),
    ("calc.fit", 2),
    ("linarith.fit", 2),
    ("calc.blocks", 8),
    ("linarith.blocks", 8),
    ("live.bool", 1),
    ("live.lrat", 1),
    ("live.cdcl", 1),
    ("live.cutsat", 1),
    ("live.search", 1),
    ("live.snapshot", 4),
    ("live.prefix", 64),
];
pub(super) fn join(n: usize, f: impl Fn(usize) -> String) -> String {
    (0..n).map(f).collect::<Vec<_>>().join(",")
}
pub(super) fn project(name: &str, n: usize) -> Point {
    let (layers, width) = match name {
        "project.chain" | "project.chain-warm" => (n, 1),
        "project.diamond" | "project.diamond-cut" => (n, 3),
        _ => (1, n),
    };
    let mut files = vec![(
        "base".to_string(),
        String::from(
            "class Pick(A: Sort) { pick: A -> A -> A }
 inst fn left -> Pick(Nat) { MkPick(|x: Nat, y: Nat| x) }
 designation + := Pick::pick; theorem seed: Nat = 0; axiom marker: Nat; register simp marker;",
        ),
    )];
    let mut prev = vec![("base".to_string(), "seed".to_string())];
    for layer in 0..=layers {
        let mut next = vec![];
        for col in 0..if layer == layers { 1 } else { width } {
            let id = layer * width + col;
            let mut src = String::new();
            for (unit, _) in &prev {
                write!(src, "import {unit}; ").unwrap();
            }
            let term = &prev[col % prev.len()].1;
            write!(
                src,
                "fn v{id} -> Nat {{ {term} + {id} }} register simp v{id};"
            )
            .unwrap();
            let unit = format!("unit{id}");
            next.push((unit.clone(), format!("v{id}")));
            files.push((unit, src));
        }
        prev = next;
    }
    let cold = matches!(name, "project.wide" | "project.chain" | "project.diamond");
    let mut edited = files.clone();
    let base = &mut edited[0].1;
    match name {
        "project.opaque" | "project.diamond-cut" => *base = base.replace("= 0;", "= 1;"),
        "project.signature" => *base = base.replace("marker: Nat", "marker: Nat -> Nat"),
        "project.register" => base.push_str(" register grind marker;"),
        "project.instance" => base.push_str(" instance Pick(Nat) { pick := |x: Nat, y: Nat| y }"),
        _ => {}
    }
    fn refs(fs: &[(String, String)]) -> Vec<(&str, &str)> {
        fs.iter()
            .map(|(k, v)| (k.as_str(), v.as_str()))
            .collect::<Vec<_>>()
    }
    let original = refs(&files);
    let sources = refs(&edited);
    median(|| {
        let cache = scratch();
        if !cold {
            modules::build(&cache.0, &original).unwrap();
        }
        let (ns, build) = timed(|| modules::build(&cache.0, &sources).unwrap());
        let checked = build.checked.len();
        assert_eq!(build.modules.len(), files.len());
        match name {
            "project.warm" | "project.chain-warm" => assert_eq!(checked, 0),
            "project.opaque" | "project.register" | "project.diamond-cut" => assert_eq!(checked, 1),
            "project.instance" => assert!(checked > n),
            _ if cold => assert_eq!(checked, files.len()),
            _ => assert!(checked > 0),
        }
        let mut point = Point {
            ns,
            checked,
            ..Point::default()
        };
        for m in build.modules.values() {
            point.bytes += m.path().metadata().unwrap().len() as usize;
            point.registry += m.registry_path().metadata().unwrap().len() as usize;
            point.decls += m.declarations().len();
        }
        point
    })
}
fn generate(name: &str, n: usize) -> (String, String) {
    let mut setup = String::new();
    let src = match name {
        "context" | "context.fit" => {
            // A dependent chain among noise binders. Shadow the outer name in a let.
            let k = n / 4;
            let noise = join(n - 2 * k - 1, |i| format!("z{i}: Nat"));
            let chain = join(k, |i| format!("x{}: Nat,h{i}: x{i} == x{}", i + 1, i + 1));
            let rules = join(k, |i| format!("h{i}"));
            format!(
                "theorem big(x0: Nat,{noise},{chain}): x0 == x{k} = {{ let z0: Nat = x0; by rw({rules}) }};"
            )
        }
        "records" => {
            setup.push_str("struct R0 { x: Nat, p: x == x } ");
            for i in 1..=n {
                write!(
                    setup,
                    "struct R{i} {{ parent: R{}, q: parent == parent }} ",
                    i - 1
                )
                .unwrap();
            }
            let path = ".parent".repeat(n);
            format!(
                "fn deep(r: R{n}) -> Nat {{ r{path}.x }} theorem eta(r: R{n}): r{path} == MkR0(r{path}.x,r{path}.p) = Refl();"
            )
        }
        "classes" => {
            let mut s = String::from("class Root<A> { val: A } ");
            for i in 0..n {
                let prev = if i == 0 {
                    "Root".into()
                } else {
                    format!("D{}", i - 1)
                };
                write!(s,"class L{i}<A> extends {prev}<A> {{ l{i}: A }} class R{i}<A> extends {prev}<A> {{ r{i}: A }} class D{i}<A> extends L{i}<A> as lhs{i}, R{i}<A> as rhs{i} {{ d{i}: A }} ").unwrap();
            }
            s
        }
        "search.hit" | "search.miss" => {
            setup.push_str(
                "axiom Missing(): Sort; axiom C(n: Nat): Sort; axiom read(inst d: C(0)): Nat; ",
            );
            if name == "search.hit" {
                setup.push_str("inst axiom first(): C(0); ");
            }
            for i in 0..n {
                write!(setup, "inst axiom d{i}(inst p: Missing): C(0); ").unwrap();
            }
            "fn query -> Nat { read() }".into()
        }
        "superclass" => {
            setup.push_str("axiom C0(A: Sort): Sort; inst axiom first(): C0(Nat); ");
            for i in 0..n {
                write!(
                    setup,
                    "axiom C{}(A: Sort): Sort; inst axiom d{i}(inst p: C{i}(Nat)): C{}(Nat); ",
                    i + 1,
                    i + 1
                )
                .unwrap();
            }
            write!(setup, "axiom read(inst d: C{n}(Nat)): Nat;").unwrap();
            "fn query -> Nat { read() }".into()
        }
        "unify.rollback" => {
            // Each candidate unifies its flexible parameter with the rigid
            // query before failing a different premise. Only the oldest wins.
            setup.push_str(
                "axiom D(A: Sort): Sort; axiom Need(i: Nat,A: Sort): Sort;
                inst axiom base(implicit A: Sort): D(A); axiom get(inst d: D(Nat)): Nat; ",
            );
            for i in 0..n {
                write!(
                    setup,
                    "inst axiom branch{i}(implicit A: Sort, inst h: Need({i}, A)): D(A); "
                )
                .unwrap();
            }
            "fn query -> Nat { get() }".into()
        }
        "unify" => {
            setup.push_str(
                "axiom choose(implicit F: Nat -> Sort, x: F(0), g: Pi(|n: Nat| F(n))): Nat;",
            );
            let term = (0..n).fold("0".to_owned(), |x, i| {
                format!("choose({x},|y{i}: Nat| y{i})")
            });
            format!("fn solve -> Nat {{ {term} }}")
        }
        "mutual" => {
            let a = join(n, |i| format!("A{i}(b: B)"));
            let b = join(n, |i| format!("B{i}(a: A)"));
            format!("mutual {{ inductive A {{ Leaf,{a} }} inductive B {{ Tip,{b} }} }}")
        }
        "indexed" => {
            let cs = join(n, |i| format!("C{i}(k: Nat): V(k)"));
            let arms = join(n, |i| format!("C{i}(_) => {i}"));
            let outer = join(n, |i| format!("C{i}(_) => match y {{ {arms} }}"));
            format!(
                "inductive V: Nat -> Sort {{ {cs} }} fn f(k: Nat,x,y: V(k)) -> Nat {{ match x {{ {outer} }} }}"
            )
        }
        "omega" => {
            setup.push_str("fn pred(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => k } }");
            let k = n / 4 + 1;
            let noise = join(n, |i| format!("z{i}: Nat"));
            let chain = join(k, |i| format!("x{}: Nat,h{i}: x{i} <= x{}", i + 1, i + 1));
            format!("theorem bound({noise},x0: Nat,{chain}): pred(x0) <= x{k} = omega();")
        }
        "ring" | "ring.sum" => {
            let vars = join(n + 1, |i| format!("x{i}"));
            let a = vars.replace(",", " + ");
            let b = vars.split(',').rev().collect::<Vec<_>>().join(" + ");
            let power = |s: &str| {
                vec![
                    format!("({s})");
                    if name == "ring" {
                        2 + usize::from(n >= 4)
                    } else {
                        1
                    }
                ]
                .join(" * ")
            };
            format!(
                "theorem poly({vars}: Nat): {} == {} = ring();",
                power(&a),
                power(&b)
            )
        }
        "simp.local" | "rw.local" => {
            setup.push_str("axiom a(n: Nat): Nat;");
            let rw = name == "rw.local";
            let rules = join(n, |i| {
                format!(
                    "p{i}: a({}) == a({})",
                    if rw { i } else { n - i - 1 },
                    if rw { i + 1 } else { n }
                )
            });
            let tac = if rw { "rw" } else { "simp" };
            let args = join(n, |i| format!("p{i}"));
            format!("theorem test({rules}): a(0) == a({n}) = by {tac}({args});")
        }
        "simp.last" | "simp.miss" | "rw.last" | "rw.miss" => {
            setup.push_str("axiom a(n: Nat): Nat; ");
            let rw = name.starts_with("rw");
            for i in 0..n {
                write!(
                    setup,
                    "axiom p{i}: a({}) == a({}); register simp p{i}; ",
                    if rw { i } else { n - i - 1 },
                    if rw { i + 1 } else { n }
                )
                .unwrap();
            }
            let args = join(n, |i| format!("p{i}"));
            let tac = if rw { "rw" } else { "simp" };
            let goal = if name.ends_with("miss") { n + 1 } else { n };
            format!("theorem test(): a(0) == a({goal}) = by {tac}({args});")
        }
        "linarith" | "calc" | "calc.fit" | "linarith.fit" | "calc.blocks" | "linarith.blocks" => {
            setup.push_str("axiom a(n: Nat): Nat; theorem init(x: Nat): x <= x = linarith(); ");
            if name.starts_with("calc") {
                // What `calc` finds in the library.
                setup.push_str("
                    class Trans<A>(R: A → A → Sort, S: A → A → Sort, T: A → A → Sort) {
                        rel_chain: (x, y, z: A) → R(x, y) → S(y, z) → T(x, z),
                    }
                    theorem le_trans(x, y, z: Nat, p: x <= y, q: y <= z): x <= z { by omega }
                    fn Le(x, y: Nat) → Sort { x <= y }
                    inst fn le_le() → Trans<Nat>(Le, Le, Le) { MkTrans(le_trans) } ");
            }
            let mut out = String::new();
            let block = if name.ends_with(".blocks") { 8 } else { n };
            for start in (0..n).step_by(block) {
                let end = start + block;
                let hs = join(block, |i| {
                    format!("h{i}: a({}) <= a({})", start + i, start + i + 1)
                });
                let proof = if name.starts_with("calc") {
                    format!(
                        "{{ calc {{ {} }} }}",
                        join(block, |i| match i {
                            0 => format!("a({start}) <= a({}) := h0", start + 1),
                            _ => format!("<= a({}) := h{i}", start + i + 1),
                        })
                    )
                } else {
                    "= linarith();".into()
                };
                write!(
                    out,
                    "theorem chain{start}({hs}): a({start}) <= a({end}) {proof} "
                )
                .unwrap();
            }
            out
        }
        _ => unreachable!(),
    };
    (setup, src)
}
// Exercise checked local domains directly even beyond the surface telescope cap.
// Every equality links the last two Nat binders. The next hypothesis uses
// the previous equality as a term, so the context cannot be checked in isolation.
fn open_context(n: usize) -> Point {
    use k1_arena::{Arena, Tag};
    let mut db = Arena::new(true);
    let nat = db.make(Tag::Nat, &[]).unwrap();
    let v0 = db.var(0).unwrap();
    let v1 = db.var(1).unwrap();
    let v2 = db.var(2).unwrap();
    let eq = db.make(Tag::Id, &[nat, v1, v0]).unwrap();
    let shifted = db.make(Tag::Id, &[nat, v2, v1]).unwrap();
    let higher = db.make(Tag::Id, &[shifted, v0, v0]).unwrap();
    let ctx = [nat, nat, eq, higher].repeat(n / 4);
    assert_eq!(ctx.len(), n);
    median(|| {
        let (ns, head) = timed(|| db.whnf_in(0, &ctx, v0, 10_000_000).unwrap());
        assert_eq!(*head, heather_k1::Node::Var(0));
        Point {
            ns,
            ..Point::default()
        }
    })
}
pub(super) fn source(name: &str, n: usize) -> Point {
    if name == "context.open" {
        return open_context(n);
    }
    let (setup, src) = generate(name, n);
    let ast = parse_file(&src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    median(|| {
        let mut m = Module::default();
        if !setup.is_empty() {
            let prefix = parse_file(&setup);
            assert!(prefix.errors.is_empty());
            m.extend(&prefix).unwrap();
        }
        let (ns, result) = timed(|| m.extend(&ast));
        if let Err(e) = &result
            && ((name.starts_with("ring") && e.message.contains("ring exhausted"))
                || (matches!(name, "context" | "calc" | "linarith")
                    && e.message.to_lowercase().contains("depth")))
        {
            return Point {
                ns,
                limit: 2,
                ..Point::default()
            };
        }
        if name.ends_with("miss") {
            let e = result.unwrap_err();
            assert!(
                !e.is_resource_error()
                    && (e.message.contains("instance")
                        || e.message.contains("could not prove")
                        || e.message.contains("mismatch")),
                "{e:?}"
            );
        } else {
            result.unwrap_or_else(|e| panic!("{e:?} at {}", &src.as_str()[e.span]));
        }
        Point {
            ns,
            ..Point::default()
        }
    })
}

#[test]
fn generated_inputs() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            for name in [
                "unify.rollback",
                "search.miss",
                "search.hit",
                "unify",
                "indexed",
                "context.fit",
                "records",
                "classes",
                "superclass",
                "mutual",
            ] {
                let p = source(name, 8);
                assert_eq!(p.limit, 0);
            }
            for (name, n) in [("context", 80), ("linarith", 64)] {
                assert_eq!(source(name, n).limit, 0, "{name} at {n}");
            }
            // One proof inside the next, on a thread like the one of the CLI.
            assert_eq!(heather_k1::nesting::deep(|| source("calc", 64).limit), 0);
            assert_eq!(source("context", 160).limit, 2);
            assert!(open_context(160).ns > 0);
        })
        .unwrap()
        .join()
        .unwrap();
}
