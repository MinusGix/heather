#![forbid(unsafe_code)]

#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_elab_v2_arena::Module;
use heather_k1::{Decl, Env, Error, Expr, Node, wire};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path};

#[test]
fn k1_in_k1() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(exercise)
        .unwrap()
        .join()
        .unwrap();
}

#[derive(Default)]
struct Replay {
    env: Env,
    exhausted: bool,
}

impl Replay {
    fn add(&mut self, decl: &Decl, name: &str) {
        assert!(!matches!(decl, Decl::Axiom { .. }), "axiom in {name}");
        if self.exhausted {
            return;
        }
        match self.env.add(decl, wire::Limits::default().fuel) {
            Ok(_) => {}
            Err(Error::Depth)
                if matches!(
                    (name, self.env.len()),
                    ("std::text::char", 871) | ("k1::elab::elab", 2272)
                ) =>
            {
                // Subsequent global indices require this declaration.
                eprintln!("reference depth exhausted in {name} at {}", self.env.len());
                self.exhausted = true;
            }
            Err(e) => panic!("reference replay in {name} at {}: {e:?}", self.env.len()),
        }
    }
}

fn load(relative: &str, expected_files: usize, expected: (usize, usize)) -> (Module, Replay) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let entry = root.join(relative);
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = Module::with_interning(true);
    let mut replay = Replay::default();
    let mut counts = (0, 0);
    let mut local_files = 0;
    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(ast.errors.is_empty(), "{}: {:?}", file.name, ast.errors);
        ast.roots.drain(..file.imports.len());
        if file.name.starts_with("k1::") {
            local_files += 1;
            for d in &ast.decls {
                match d.kind.item {
                    Item::Import(..) | Item::Namespace(..) => continue,
                    Item::Axiom(..) => panic!("axiom in {}", file.name),
                    Item::Theorem(..) => counts.1 += 1,
                    _ => {}
                }
                counts.0 += 1;
            }
        }
        let start = module.len();
        let mut batch = Vec::new();
        module
            .extend_with(&ast, |d| batch.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
        for decl in module.reference_batch(start, &batch).unwrap() {
            replay.add(&decl, &file.name);
        }
    }
    assert_eq!(local_files, expected_files);
    assert_eq!(counts, expected, "{relative} declarations and theorems");
    eprintln!(
        "k1: {counts:?}, reference replayed {} of {} slots",
        replay.env.len(),
        module.len()
    );

    (module, replay)
}

// Quote reference types for the differential fixtures. Unhandled shapes
// fail the test instead of dropping a comparison.
fn quote(ty: &Expr) -> String {
    match &**ty {
        Node::Nat => "ENat".into(),
        Node::Var(i) => format!("Var({i})"),
        Node::Const(i, ls) if ls.is_empty() => format!("Const({i}, NoneL)"),
        Node::Pi(a, b) => format!("Pi({}, {})", quote(a), quote(b)),
        Node::Id(t, a, b) => format!("EId({}, {}, {})", quote(t), quote(a), quote(b)),
        other => panic!("unexpected fixture type {other:?}"),
    }
}

fn exercise() {
    let (kernel, reference) = load("k1/kernel/decoder.hthr", 4, (197, 9));
    assert_eq!(kernel.len(), reference.env.len());
    let (mut module, mut replay) = load("k1/elab/pipeline.hthr", 10, (282, 36));
    // Rust supplies both the parser outcome and the size of the checked
    // signature. None and Some(0) distinguish rejection from an empty file.
    for (i, (src, valid)) in [
        ("fn id(x:Nat)->Nat{x}", true),
        ("fn one()->Nat{1}", true),
        ("fn f()->(x:Nat)->Nat{|x:Nat|x}", true),
        ("inductive I{A}fn f()->I{A}", true),
        ("fn f()->Nat{0}fn g()->Nat{f()}", true),
        ("theorem t(x:Nat):x == x{Refl()}", true),
        ("inductive I { A, B(x:Nat) }", true),
        ("struct Box { val:Nat }", true),
        ("fn f()->Nat{Nat}", false),
        ("fn f()->Nat{nope}", false),
        ("theorem t():0 == 1{Refl()}", false),
        ("fn f(->Nat{0}", false),
    ]
    .into_iter()
    .enumerate()
    {
        let ast = parse_file(src);
        let parsed = ast.errors.is_empty().then_some(ast.roots.len());
        let mut host = Module::with_interning(true);
        let mut batch = Vec::new();
        let result = host.extend_with(&ast, |d| batch.push(d));
        assert!(!result.as_ref().is_err_and(|e| e.is_resource_error()));
        assert_eq!(result.is_ok(), valid, "{src}: {result:?}");
        let mut last_type = None;
        let checked = result.ok().map(|()| {
            let mut env = Env::default();
            for d in host.reference_batch(0, &batch).unwrap() {
                env.add(&d, wire::Limits::default().fuel).unwrap();
            }
            assert_eq!(env.len(), host.len());
            if matches!(
                ast[*ast.roots.last().unwrap()].kind.item,
                Item::Fn(..) | Item::Theorem(..)
            ) {
                last_type = Some(quote(&env.decl((env.len() - 1) as u32).unwrap().ty));
            }
            env.len()
        });
        let codes = src.chars().map(u32::from).collect::<Vec<_>>();
        if let [root] = ast.roots.as_slice()
            && parsed.is_some()
        {
            let (tag, header) = match &ast[*root].kind.item {
                Item::Fn(h, ..) => ("SFn(n, _, _, _)", h),
                Item::Theorem(h, ..) => ("STheorem(n, _, _, _)", h),
                Item::Inductive(h, ..) => ("SInductive(n, _)", h),
                Item::Struct(h, ..) => ("SStruct(n, _)", h),
                other => panic!("unexpected fixture {other:?}"),
            };
            let name = ast[header.name.kind]
                .chars()
                .map(u32::from)
                .collect::<Vec<_>>();
            let proof = format!(
                "theorem diff_header_{i}(): (match parse({codes:?}) {{
                Some({tag}) => n, _ => Nil<Nat>,
            }}) == {name:?} {{ Refl() }}"
            );
            module
                .extend(&parse_file(&proof))
                .unwrap_or_else(|e| panic!("{src}\n{proof}\n{e:?}"));
        }
        if let Some(ty) = last_type {
            let proof = format!(
                "theorem diff_type_{i}(): (match pipeline({codes:?}) {{
                    Some(MkElabEnv(Entry(_, t, _, _, _), _, _)) => Some(t),
                    _ => None<Expr>,
                }}) == Some({ty}) {{ Refl() }}"
            );
            module
                .extend(&parse_file(&proof))
                .unwrap_or_else(|e| panic!("{src}\n{proof}\n{e:?}"));
        }
        for (stage, call, value, expected) in [
            ("parse", "parse_file", "len(x)", parsed),
            ("check", "pipeline", "x.next", checked),
        ] {
            let rhs = expected.map_or_else(|| "None<Nat>".into(), |n| format!("Some({n})"));
            let proof = format!(
                "theorem diff_{stage}_{i}(): (match {call}({codes:?}) {{
                    None => None<Nat>, Some(x) => Some({value})
                }}) == {rhs} {{ Refl() }}"
            );
            let start = module.len();
            let mut batch = Vec::new();
            module
                .extend_with(&parse_file(&proof), |d| batch.push(d))
                .unwrap_or_else(|e| panic!("{src}\n{proof}\n{e:?}"));
            for decl in module.reference_batch(start, &batch).unwrap() {
                replay.add(&decl, src);
            }
        }
    }
    load("k1/entry.hthr", 14, (448, 109));
}
