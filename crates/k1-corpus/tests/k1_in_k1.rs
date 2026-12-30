#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
use heather_k1_modules::files;

use heather_elab_v2_arena::Module;
use heather_k1::{Decl, Env, Expr, Node, wire};
use heather_syntax_v2::{Header, Item, Surface, parse_file};
use std::{fs, path::Path};

#[test]
fn decoder_replays_alone() {
    heather_k1::nesting::deep(|| {
        let (kernel, reference) = load("k1/kernel/decoder.hthr");
        assert_eq!(kernel.len(), reference.env.len());
    });
}

#[test]
fn pipeline_agrees_with_rust() {
    heather_k1::nesting::deep(exercise);
}

#[test]
fn real_modules_elaborate_alike() {
    heather_k1::nesting::deep(|| {
        let (entry, replay) = load("k1/entry.hthr");
        real_modules(&Rc::new(replay.runner), &entry);
    });
}

#[derive(Default)]
struct Replay {
    env: Env,
    runner: Runner,
}

impl Replay {
    fn add(&mut self, decl: &Decl, name: &str) {
        self.runner.add(decl);
        assert!(!matches!(decl, Decl::Axiom { .. }), "axiom in {name}");
        self.env
            .add(decl, wire::Limits::default().fuel)
            .unwrap_or_else(|e| panic!("reference replay in {name} at {}: {e:?}", self.env.len()));
    }

    /// Take a proof of the library as given. `tests/library.rs` in k1-cli has
    /// the reference kernel check them all.
    fn add_library(&mut self, decl: &Decl, name: &str) {
        let Decl::Def { univ_params, ty, reducible: false, .. } = decl else { return self.add(decl, name) };
        self.runner.add(decl);
        let statement = Decl::Axiom { univ_params: *univ_params, ty: ty.clone() };
        self.env
            .add(&statement, wire::Limits::default().fuel)
            .unwrap_or_else(|e| panic!("statement in {name} at {}: {e:?}", self.env.len()));
    }
}

fn load(relative: &str) -> (Module, Replay) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let entry = root.join(relative);
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = Module::with_interning(true);
    let mut replay = Replay::default();
    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(ast.errors.is_empty(), "{}: {:?}", file.name, ast.errors);
        ast.roots.drain(..file.imports.len());
        let start = module.len();
        let mut batch = Vec::new();
        module.enter(&file.name);
        module
            .extend_with(&ast, |d| batch.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
        arena::has_all(&module, &ast, start);
        for decl in module.reference_batch(start, &batch).unwrap() {
            replay.add_library(&decl, &file.name);
        }
    }
    eprintln!(
        "{relative}: reference replayed {} of {} slots",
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
    let (mut module, mut replay) = load("k1/elab/pipeline.hthr");
    // Rust supplies both the parser outcome and the size of the checked
    // signature. None and Some(0) distinguish rejection from an empty file.
    for (i, (src, valid)) in [
        ("fn id(x:Nat)->Nat{x}", true),
        ("fn one()->Nat{1}", true),
        ("fn f()->(x:Nat)->Nat{λ (x:Nat) => x}", true),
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
                    Some(ElabEnv::mk(Entry(_, t, _, _, _), _, _, _, _, _)) => Some(t),
                    _ => None<Expr>,
                }}) == Some({ty}) {{ Refl() }}"
            );
            module
                .extend(&parse_file(&proof))
                .unwrap_or_else(|e| panic!("{src}\n{proof}\n{e:?}"));
        }
        for (stage, call, value, expected) in [
            ("parse", "parse_file", "List::len(x)", parsed),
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
}

// A small call-by-need runner for the *already arena-checked* functions.
// Evaluating source lists by kernel conversion runs into the reference
// depth limit before the end of a real declaration. No typing decisions
// are delegated to this runner. Rust replay checks the resulting bytes.
use heather_k1::FieldDecl;
use std::{cell::LazyCell, rc::Rc};

type NatCache = std::cell::RefCell<std::collections::HashMap<(u64, u64), Value>>;

enum Slot {
    Binary(Expr, NatCache),
    Def(Expr),
    Data,
    Projection(usize, usize),
    Recursor(usize, Vec<Vec<usize>>),
}

#[derive(Default)]
struct Runner(Vec<Slot>);

type Lazy = Rc<LazyCell<Value, Box<dyn FnOnce() -> Value>>>;
type Locals = Rc<Vec<Value>>;

#[derive(Clone)]
enum Value {
    Thunk(Lazy),
    Lambda(Expr, Locals),
    Head(u32, Vec<Value>),
    Nat(u64),
}

fn delay(f: impl FnOnce() -> Value + 'static) -> Value {
    Value::Thunk(Rc::new(LazyCell::new(Box::new(f))))
}

impl Value {
    fn force(&self) -> &Self {
        match self {
            Self::Thunk(t) => t.force(),
            _ => self,
        }
    }

    fn head(&self) -> (u32, &[Value]) {
        let Self::Head(id, args) = self.force() else { panic!("expected constructor") };
        (*id, args)
    }

    fn nat(&self) -> u64 {
        let Self::Nat(n) = self.force() else { panic!("expected Nat") };
        *n
    }
}

impl Runner {
    fn add(&mut self, d: &Decl) {
        match d {
            Decl::Def { ty, body, .. } => {
                // Memoize closed, first-order scalar calls. In particular the
                // lexer compares every identifier against the same keywords.
                let scalar = matches!(&**ty, Node::Pi(a, t) if matches!(**a, Node::Nat)
                    && matches!(&**t, Node::Pi(b, u) if matches!(**b, Node::Nat)
                        && matches!(**u, Node::Nat | Node::Const(..))));
                self.0.push(if scalar { Slot::Binary(body.clone(), NatCache::default()) }
                    else { Slot::Def(body.clone()) });
            },
            Decl::CoInd(c) => self.0.extend((0..2 + c.fields.len()).map(|_| Slot::Data)),
            Decl::Axiom { .. } => panic!("unexpected axiom"),
            Decl::IndBlock(b) => {
                let params = b.params.len();
                self.0.extend(b.members.iter().map(|_| Slot::Data));
                let ctors: Vec<_> = b.members.iter().flat_map(|m| &m.ctors).collect();
                self.0.extend(ctors.iter().map(|_| Slot::Data));
                if b.eta {
                    self.0.extend((0..ctors[0].fields.len()).map(|i| Slot::Projection(params, i)));
                } else if b.members.len() == 1 && b.members[0].indices.is_empty() {
                    let recs = ctors.iter().map(|c| c.fields.iter().enumerate()
                        .filter_map(|(i, f)| matches!(f, FieldDecl::Rec { .. }).then_some(i))
                        .collect()).collect();
                    self.0.push(Slot::Recursor(params, recs));
                } else {
                    self.0.extend(b.members.iter().map(|_| Slot::Data));
                }
            }
        }
    }

    fn suspend(self: &Rc<Self>, e: &Expr, locals: &Locals) -> Value {
        if let Node::Var(i) = **e {
            return locals[locals.len() - 1 - i as usize].clone();
        }
        let (vm, e, locals) = (self.clone(), e.clone(), locals.clone());
        delay(move || vm.eval(&e, &locals))
    }

    fn eval(self: &Rc<Self>, e: &Expr, locals: &Locals) -> Value {
        match &**e {
            Node::Var(i) => locals[locals.len() - 1 - *i as usize].force().clone(),
            Node::Const(i, _) => match &self.0[*i as usize] {
                Slot::Def(body) => self.eval(body, &Rc::default()),
                _ => Value::Head(*i, vec![]),
            },
            Node::Lam(_, b) => Value::Lambda(b.clone(), locals.clone()),
            Node::App(f, x) => self.apply(self.eval(f, locals), self.suspend(x, locals)),
            Node::NatLit(n) => Value::Nat(*n),
            Node::Zero => Value::Nat(0),
            Node::Succ(x) => Value::Nat(self.eval(x, locals).nat() + 1),
            Node::ElimNat(_, z, s, n) => {
                self.fold(self.suspend(z, locals), self.suspend(s, locals), self.eval(n, locals).nat())
            }
            node => panic!("unexpected computation {node:?}"),
        }
    }

    fn fold(self: &Rc<Self>, z: Value, s: Value, n: u64) -> Value {
        if n == 0 {
            return z.force().clone();
        }
        let f = self.apply(s.force().clone(), Value::Nat(n - 1));
        let vm = self.clone();
        self.apply(f, delay(move || vm.fold(z, s, n - 1)))
    }

    fn apply(self: &Rc<Self>, f: Value, x: Value) -> Value {
        match f {
            Value::Lambda(b, mut locals) => {
                Rc::make_mut(&mut locals).push(x);
                self.eval(&b, &locals)
            }
            Value::Head(i, mut args) => match &self.0[i as usize] {
                Slot::Binary(body, cache) if args.len() == 1 => {
                    let key = (args[0].nat(), x.nat());
                    if let Some(v) = cache.borrow().get(&key) { return v.clone(); }
                    let f = self.eval(body, &Rc::default());
                    let v = self.apply(self.apply(f, Value::Nat(key.0)), Value::Nat(key.1));
                    if matches!(&v, Value::Nat(_)) || matches!(&v, Value::Head(_, args) if args.is_empty()) {
                        cache.borrow_mut().insert(key, v.clone());
                    }
                    v
                }
                Slot::Projection(p, j) if args.len() == *p => x.head().1[p + j].force().clone(),
                Slot::Recursor(p, recs) if args.len() == p + 1 + recs.len() => {
                    let (ctor, fields) = x.head();
                    let which = ctor as usize + recs.len() - i as usize;
                    let mut out = args[p + 1 + which].force().clone();
                    for field in &fields[*p..] {
                        out = self.apply(out, field.clone());
                    }
                    for j in &recs[which] {
                        let (vm, rec, child) = (self.clone(), Value::Head(i, args.clone()), fields[p + j].clone());
                        out = self.apply(out, delay(move || vm.apply(rec, child)));
                    }
                    out
                }
                _ => {
                    args.push(x);
                    Value::Head(i, args)
                }
            },
            _ => panic!("expected a function"),
        }
    }

    fn call(self: &Rc<Self>, module: &Module, name: &str, x: Value) -> Value {
        let Slot::Def(body) = &self.0[module.lookup(name).unwrap() as usize] else { panic!("{name}") };
        self.apply(self.eval(body, &Rc::default()), x)
    }
}

fn source(module: &Module, src: &str) -> Value {
    let nat = Value::Nat(0); // erased List parameter
    let nil = Value::Head(module.lookup("Nil").unwrap(), vec![nat.clone()]);
    let cons = module.lookup("Cons").unwrap();
    src.chars().rev().fold(nil, |tail, c| {
        Value::Head(cons, vec![nat.clone(), Value::Nat(c as u64), tail])
    })
}

fn list(module: &Module, mut v: &Value) -> Vec<u32> {
    let mut out = Vec::new();
    let cons = module.lookup("Cons").unwrap();
    while v.head().0 == cons {
        let (_, args) = v.head();
        out.push(args[1].nat().try_into().unwrap());
        v = &args[2];
    }
    assert_eq!(v.head().0, module.lookup("Nil").unwrap());
    out
}


// The object elaborator checks at universe zero. Instantiate Rust's
// generalized parameters there, retaining the recursor's own motive
// universe. This is applied only to the expected signature.
fn base_type(ty: &Expr, env: &Env, motive: Option<u16>) -> Expr {
    use heather_k1::{Kind, LevelExpr};
    let level = |l: &LevelExpr| {
        let mut out = LevelExpr::constant(l.floor());
        for &(i, k) in l.offsets() {
            if Some(i) == motive {
                out = out.max(&LevelExpr::param(0).add(k).unwrap());
            }
        }
        out
    };
    if let Node::Const(i, ls) = &**ty {
        let levels = if matches!(env.decl(*i).unwrap().kind, Kind::Rec { .. }) {
            vec![level(ls.last().unwrap())]
        } else {
            vec![]
        };
        return Node::Const(*i, levels).expr();
    }
    ty.map(&mut (), |_, e, _| Ok(base_type(e, env, motive)), |_, l| Ok(level(l))).unwrap().expr()
}

fn differential(vm: &Rc<Runner>, module: &Module, label: &str, src: &str, exact: bool) {
    eprintln!("checking {label}");
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{label}: {:?}", ast.errors);
    let mut host = Module::with_interning(true);
    let mut batch = Vec::new();
    host.extend_with(&ast, |d| batch.push(d)).unwrap_or_else(|e| panic!("{label}: {e:?}"));
    let decls = host.reference_batch(0, &batch).unwrap();
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let expected = wire::encode(&decls).unwrap();
    let reference = wire::replay(&expected, wire::Limits::default()).unwrap();

    let parsed = vm.call(module, "parse_file", source(module, src));
    let id = |s| module.lookup(s).unwrap_or_else(|| panic!("missing {s}"));
    assert_eq!(parsed.head().0, id("Some"), "{label}: parse");
    let mut cursor = &parsed.head().1[1];
    for root in &ast.roots {
        assert_eq!(cursor.head().0, id("Cons"));
        let (tag, fields) = cursor.head().1[1].head();
        let (kind, name) = match &ast[*root].kind.item {
            Item::Fn(h, ..) => ("SFn", h.name),
            Item::Theorem(h, ..) => ("STheorem", h.name),
            Item::Inductive(h, ..) => ("SInductive", h.name),
            Item::Struct(h, ..) if ast.syntax.iter().any(|s| matches!(s, Surface::Class(d, _) if d == root)) => ("SClass", h.name),
            Item::Struct(h, ..) => ("SStruct", h.name),
            Item::Namespace(n, _) => ("SNamespace", *n),
            other => panic!("{other:?}"),
        };
        let (mut tag, mut fields) = if ast[*root].kind.instance {
            assert_eq!(tag, id("SInstance"), "{label}");
            fields[0].head()
        } else {
            (tag, fields)
        };
        // `fn A::f` is a declaration inside the namespace `A`.
        for owner in Module::qualifier(&ast, *root) {
            assert_eq!(tag, id("SNamespace"), "{label}");
            assert_eq!(list(module, &fields[0]), ast[owner.kind].chars().map(u32::from).collect::<Vec<_>>());
            (tag, fields) = fields[1].head();
        }
        assert_eq!(tag, id(kind), "{label}");
        assert_eq!(list(module, &fields[0]), ast[name.kind].chars().map(u32::from).collect::<Vec<_>>());
        cursor = &cursor.head().1[2];
    }
    assert_eq!(cursor.head().0, id("Nil"));

    let checked = vm.call(module, "check_parsed", parsed);
    assert_eq!(checked.head().0, id("Some"), "{label}: check");
    let env = checked.head().1[1].clone();
    assert_eq!(env.head().1[1].nat() as usize, host.len(), "{label}: checked signature");
    let encoded = vm.call(module, "encode_env", env);
    let bytes: Vec<_> = list(module, &encoded).into_iter().map(|n| u8::try_from(n).unwrap()).collect();
    assert_eq!(bytes, wire::encode(&wire::decode(&bytes).unwrap()).unwrap(), "{label}: canonical bytes");
    let actual = wire::replay(&bytes, wire::Limits::default()).unwrap_or_else(|e| panic!("{label}: replay {e:?}"));
    assert_eq!(actual.len(), reference.len());
    for i in 0..reference.len() as u32 {
        let entry = reference.decl(i).unwrap();
        let rec = matches!(entry.kind, heather_k1::Kind::Rec { .. });
        let slot = actual.decl(i).unwrap();
        assert_eq!(slot.univ_params, u16::from(rec));
        assert_eq!(std::mem::discriminant(&entry.kind), std::mem::discriminant(&slot.kind));
        let ty = base_type(&entry.ty, &reference, rec.then(|| entry.univ_params - 1));
        assert_eq!(slot.ty, ty, "{label}: slot {i}");
    }
    if exact {
        assert_eq!(bytes, expected, "{label}: wire");
    }
    eprintln!("{label}: {} declarations, {} slots, {} bytes, exact = {}", ast.roots.len(), actual.len(), bytes.len(), bytes == expected);
}

// Take whole declarations verbatim at syntax-v2 source boundaries.
// Dependencies and declaration order are explicit until the module driver.
fn select(path: &str, names: &[&str]) -> String {
    let src = fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib").join(path)).unwrap();
    let ast = parse_file(&src);
    assert!(ast.errors.is_empty());
    let qualified = |h: &Header| {
        let owner = ast.syntax.iter().find_map(|s| match s {
            Surface::Qualifier(n, path) if *n == h.name => Some(path.as_slice()),
            _ => None,
        }).unwrap_or_default();
        owner.iter().chain([&h.name]).map(|n| ast[n.kind]).collect::<Vec<_>>().join("::")
    };
    names.iter().map(|n| {
        let d = ast.roots.iter().map(|&r| &ast[r]).find(|d| match &d.kind.item {
            Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Inductive(h, ..) | Item::Struct(h, ..) => qualified(h) == *n,
            Item::Namespace(name, _) => format!("namespace {}", ast[name.kind]) == *n,
            _ => false,
        }).unwrap_or_else(|| panic!("missing {n} in {path}"));
        &src.as_str()[d.span]
    }).collect::<Vec<_>>().join("\n")
}

fn real_modules(vm: &Rc<Runner>, module: &Module) {
    let exact = |label, src: &str| differential(vm, module, label, src, true);
    let run = |label, src: &str| differential(vm, module, label, src, false);
    for src in [
        "fn id(x:Nat)->Nat{x}",
        "inductive I{A}fn f()->I{A}",
        "struct Box { val:Nat }",
        "theorem t(x:Nat):x == x{Refl()}",
    ] {
        exact(src, src);
    }
    exact("let", "fn f(n: Nat) -> Nat { let x = n; { let y: Nat = x; y } }");
    exact("namespace", "namespace Foo { fn a -> Nat { 0 } fn b -> Nat { a } } fn c -> Nat { Foo::b }");
    exact("dependent", "theorem dep(n:Nat):n == n{match n{Zero=>Refl(),Succ(k)=>Refl()}}");
    let core = |name, items: &[&str]| select(&format!("std/core/{name}.hthr"), items);
    run("logic", &core("logic", &[
        "Void", "false_elim", "Not", "not_intro", "absurd_of", "not_not_intro", "mt",
        "And", "and_swap", "and_curry", "and_uncurry", "Or", "or_swap", "or_elim", "or_resolve",
    ]));
    run("bool", &core("bool", &[
        "Bool", "namespace Bool",
        "Bool::and_assoc", "Bool::and_true_l", "Bool::and_true_r", "Bool::and_comm",
    ]));
    run("option", &core("option", &[
        "Option", "Option::map", "Option::bind", "Option::unwrap_or",
        "Option::unwrap_or_some", "Option::unwrap_or_of_some", "Option::unwrap_or_of_none",
    ]));
    run("pair", include_str!("../../../lib/std/core/pair.hthr"));
    run("result", &format!("{}\n{}", core("logic", &["Bind", "Pointed"]), core("result", &[
        "Result", "Result::map", "Result::bind", "Result::map_err", "Result::unwrap_or",
        "Result::fold", "Result::fold_ok", "Result::fold_err", "bind_result", "pointed_result",
    ])));
    let list = [
        select("std/data/list/core.hthr", &["List", "List::len", "List::map"]),
        select("std/data/list/list.hthr", &[
            // Without `len_cons` and `map_cons`: the checker in Heather doesn't know `xs.len()` yet.
            "List::append", "len_nil", "map_nil", "rev_acc", "rev_fast",
        ]),
    ].join("\n");
    // The parser in Heather doesn't know the names of operators yet.
    run("List", &list.replace("append as ++", "append"));
    let level = select("k1/kernel/level.hthr", &[
        "Digits", "wire_digit", "LevelExpr", "Levels", "map_levels", "arity",
    ]);
    exact("level", &level);
    exact("expr", &format!("{}\n{}", level, select("k1/kernel/expr.hthr", &["Expr", "walk"])));
    run("inference", "
        inductive Bool { false, true }
        inductive Option<A> { None, Some(v: A) }
        inductive List<A> { Nil, Cons(x: A, t: List<A>) }
        struct Pair<A, B> { fst: A, snd: B }
        fn demo -> List<Nat> {
            let p = Pair::mk(true, 0);
            let o = Some(5);
            let xs = Cons(1, Nil);
            if let Some(x) = o { if p.fst { [x, p.snd] } else { xs } } else { Nil }
        }
    ");
    run("connectives", "
        struct And<P, Q> { left: P, right: Q }
        inductive Or<P, Q> { Inl(p: P), Inr(q: Q) }
        struct Iff<P, Q> { mp: P → Q, mpr: Q → P }
        struct Pair<A, B> { fst: A, snd: B }
        fn Not(P: Sort) → Sort { P → Empty }
        theorem conj_assoc<P, Q, R>(h: P ∧ Q ∧ R): (P ∧ Q) ∧ R { And::mk(And::mk(h.left, h.right.left), h.right.right) }
        theorem disj_prec<P, Q, R>(h: P ∧ Q ∨ R): R ∨ Q ∧ P {
            match h {
                Inl(pq) => Inr(And::mk(pq.right, pq.left)),
                Inr(r) => Inl(r),
            }
        }
        theorem iff_chain<P, Q, R>(h: P ↔ Q ↔ R): Iff<Iff<P, Q>, R> { h }
        theorem not_conj<P, Q>(h: ¬P ∧ Q): Q { h.right }
        fn pair_swap<A, B, C>(p: A × B × C) → (C × B) × A { Pair::mk(Pair::mk(p.snd.snd, p.snd.fst), p.fst) }
    ");
    for src in [
        "inductive Option<A>{None,Some(v:A)} fn f -> Nat { let x = None; 0 }",
        "struct Pair<A,B>{fst:A,snd:B} fn f -> Pair<Nat,Nat>{ Pair::mk(Triv,0) }",
    ] {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty());
        let err = Module::default().extend(&ast).unwrap_err();
        assert!(!err.is_resource_error());
        let parsed = vm.call(module, "parse_file", source(module, src));
        assert_eq!(parsed.head().0, module.lookup("Some").unwrap());
        let rejected = vm.call(module, "check_parsed", parsed);
        assert_eq!(rejected.head().0, module.lookup("None").unwrap());
    }

    // Run each declaration independently. This bounds memory while
    // covering every source declaration, including imports and instances.
    for path in ["k1/kernel/level", "k1/kernel/expr"] {
        eprintln!("full parse: {path}");
        let src = fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib").join(format!("{path}.hthr"))).unwrap();
        let ast = parse_file(&src);
        assert!(ast.errors.is_empty());

        for (i, root) in ast.roots.iter().enumerate() {
            let decl = &src.as_str()[ast[*root].span];
            let d = vm.call(module, "parse", source(module, decl));
            assert_eq!(d.head().0, module.lookup("Some").unwrap(), "{path} {i}: {decl}");
        }
    }
}

// Keep the object signature across file boundaries. Feed declarations
// separately to bound the evaluator's live token and DAG storage. Each
// emitted record uses absolute global slots, so it can be replayed only
// after the preceding records. Rust repacks the stream into one DAG.
#[test]
fn core_in_order() {
    heather_k1::nesting::deep(check_core);
}

fn check_core() {
    let (m, replay) = load("k1/entry.hthr");
    let vm = Rc::new(replay.runner);
    let id = |n| m.lookup(n).unwrap();
    let mut env = vm.eval(&Node::Const(id("empty_env"), vec![]).expr(), &Rc::default());
    let mut records = Vec::new();
    let mut host = Module::with_interning(true);
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/std/core");
    for name in ["logic", "bool", "option", "pair", "result"] {
        let src = fs::read_to_string(root.join(format!("{name}.hthr"))).unwrap();
        let mut ast = parse_file(&src);
        assert!(ast.errors.is_empty());
        let start = records.len();
        let mut definitions = Vec::new();
        for &root in &ast.roots {
            let text = &src.as_str()[ast[root].span];
            let parsed = vm.call(&m, "parse", source(&m, text));
            assert_eq!(parsed.head().0, id("Some"), "{name}: parse {text}");
            let d = parsed.head().1[1].clone();
            if matches!(ast[root].kind.item, Item::Import(..)) {
                assert_eq!(d.head().0, id("SImport"));
                continue;
            }
            definitions.push(root);
            let out = vm.apply(vm.call(&m, "elaborate", env), d);
            assert_eq!(out.head().0, id("Some"), "{name}: rejected {text}");
            env = out.head().1[1].clone();
            // A namespace appends one record per member, newest first.
            let added = match &ast[root].kind.item {
                Item::Namespace(_, members) => members.len(),
                _ => 1,
            };
            let mut history = &env.head().1[4];
            let mut batch = Vec::new();
            for _ in 0..added {
                assert_eq!(history.head().0, id("Cons"));
                batch.push(history.head().1[1].clone());
                history = &history.head().1[2];
            }
            for record in batch.into_iter().rev() {
                let ty = Value::Nat(0); // erased List parameter
                let nil = Value::Head(id("Nil"), vec![ty.clone()]);
                let singleton = Value::Head(id("Cons"), vec![ty, record, nil]);
                let output = vm.call(&m, "encode", singleton);
                let bytes: Vec<u8> = list(&m, &output).into_iter()
                    .map(|b| u8::try_from(b).unwrap()).collect();
                let decoded = wire::decode(&bytes).unwrap();
                assert_eq!(decoded.len(), 1);
                assert!(!matches!(decoded[0], Decl::Axiom { .. }));
                assert_eq!(bytes, wire::encode(&decoded).unwrap(), "{name}: {text}");
                records.extend(decoded);
            }
        }
        assert!(records.len() > start, "{name}");
        ast.roots = definitions;
        host.extend(&ast).unwrap();
        // Exclude `#proof/` helper theorems lifted out of definitions by the host
        // elaborator; k1-in-k1's minimal elaborator does not lift proofs.
        let source_slots = (0..host.len() as u32).filter(|&i| host.lifted_name(i).is_none()).count();
        assert_eq!(env.head().1[1].nat() as usize, source_slots, "{name}");
        let bytes = wire::encode(&records).unwrap();
        let checked = wire::replay(&bytes, wire::Limits::default()).unwrap();
        assert_eq!(checked.len(), source_slots, "{name}");
        eprintln!("{name}: {} declarations, {} cumulative slots", records.len() - start, checked.len());
    }
}
