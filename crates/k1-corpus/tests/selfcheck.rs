use heather_k1_modules::files;

#[path = "support/arena.rs"]
pub mod arena;
use arena::Module;
use heather_k1::{Decl, Env, Error, Expr, Kind, LevelExpr as L, Node::*, wire};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path};

#[test]
fn selfcheck() {
    // Leave room for forcing and dropping the long quoted input lists.
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(exercise)
        .unwrap()
        .join()
        .unwrap();
}

fn checker() -> (Module, Vec<Decl>) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("selfcheck");
    let entry = root.join("examples.hthr");
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = Module::default();
    let mut decls = Vec::new();
    let counts = [
        ("level", 44, 5),
        ("expr", 10, 0),
        ("check", 83, 0),
        ("decoder", 56, 2),
        ("examples", 33, 20),
    ];
    assert_eq!(sources.len(), counts.len());
    assert_eq!(
        fs::read_dir(&root)
            .unwrap()
            .map(|f| f.unwrap().path())
            .filter(|p| p.extension().is_some_and(|e| e == "hthr"))
            .count(),
        sources.len()
    );
    for (file, (name, count, nproofs)) in sources.into_iter().zip(counts) {
        assert_eq!(file.name, name);
        assert!(!file.text.contains("sorry"));
        assert!(!file.text.contains("c0_high"));
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        ast.roots.drain(..file.imports.len());
        let proofs = ast
            .decls
            .iter()
            .filter(|d| matches!(d.kind.item, Item::Theorem(..)))
            .count();
        let before = decls.len();
        module
            .extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
        assert_eq!((decls.len() - before, proofs), (count, nproofs), "{name}");
    }
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    (module, decls)
}

fn exercise() {
    let (module, mut decls) = checker();
    let current = wire::encode(&decls).unwrap();
    let mut env = wire::replay(&current, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.env().len());
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));

    let mut reader = Reader {
        env: &mut env,
        module: &module,
        verdicts: [0, 0],
    };
    reader.paths_and_squash();
    reader.observations();
    reader.signature_depth();
    reader.budgets();
    reader.literals();
    // Migrated to v2 with eta=false, preserving the original DAG.
    // Frozen via wire::encode(&decls) at e2f3b3946, before adding tag 28
    // support. Also replay the current checker, including its new evaluator.
    let ff = include_bytes!("../selfcheck/ff.k1w");
    assert_eq!(u32::from_le_bytes(ff[4..8].try_into().unwrap()), 10_471);
    assert_eq!(wire::decode(ff).unwrap().len(), 196);
    reader.corpus("FF", ff, 196, true);
    reader.corpus("current", &current, decls.len(), true);
    // Check that replay reaches and checks even the last body.
    let Some(Decl::Def { body, .. }) = decls.last_mut() else { unreachable!() };
    *body = NatLit(0).expr();
    reader.corpus("bad last proof", &wire::encode(&decls).unwrap(), decls.len(), false);

    for name in [
        "identity_ok",
        "add_ok",
        "computed_ok",
        "first_ok",
        "second_ok",
        "unit_ok",
        "empty_ok",
    ] {
        reader.verdict(name, Ok(()));
    }
    reader.verdict("bad_app", Err(Error::Expected("Pi")));
    reader.verdict("bad_level", Err(Error::Level));
    reader.verdict("bad_refl", Err(Error::Mismatch));
    reader.verdict("bad_k", Err(Error::Mismatch));
    reader.verdict("bad_argument", Err(Error::Mismatch));
    reader.verdict("bad_universe", Err(Error::Mismatch));
    for (name, operation) in [
        ("sum_value", "normalize"),
        ("first_value", "whnf"),
        ("second_value", "whnf"),
    ] {
        let (lhs, rhs) = reader.equation(name);
        let (id, args) = spine(lhs);
        assert_eq!(id, reader.id(operation));
        assert!(
            Env::default()
                .def_eq(0, &reader.term(args[2]), &reader.term(rhs), FUEL)
                .unwrap(),
            "{name}"
        );
    }
    reader.wire_sort();
    reader.extended();
    reader.files();
    assert_eq!(reader.verdicts, [127, 80]); // rejected, accepted
}

// Read the actual quoted inputs from the checked theorem statements.
// This keeps the native comparison independent of the prototype's rules
// without maintaining a second copy of each example.
struct Reader<'a> {
    env: &'a mut Env,
    module: &'a Module,
    verdicts: [usize; 2],
}

const FUEL: u64 = 10_000_000;

impl Reader<'_> {
    fn id(&self, name: &str) -> u32 {
        self.module
            .lookup(name)
            .unwrap_or_else(|| panic!("missing {name}"))
    }

    fn whnf(&self, e: &Expr) -> Expr {
        self.env.whnf(0, e, FUEL).unwrap()
    }

    fn natural(&self, e: &Expr) -> u64 {
        match &*self.whnf(e) {
            NatLit(n) => *n,
            Zero => 0,
            Succ(n) => 1 + self.natural(n),
            other => panic!("expected numeral, got {other:?}"),
        }
    }

    fn digits(&self, e: &Expr) -> u64 {
        let value = self.whnf(e);
        let (id, args) = spine(&value);
        match args.as_slice() {
            [] if id == self.id("Done") => 0,
            [b, tail] if id == self.id("Digit") => self.natural(b) + 256 * self.digits(tail),
            _ => panic!("unexpected digits {value:?}"),
        }
    }

    fn levels(&self, e: &Expr) -> Vec<L> {
        let value = self.whnf(e);
        let (id, args) = spine(&value);
        match args.as_slice() {
            [] if id == self.id("NoneL") => vec![],
            [l, tail] if id == self.id("MoreL") => {
                let mut out = vec![self.level(l)];
                out.extend(self.levels(tail));
                out
            }
            _ => panic!("unexpected levels {value:?}"),
        }
    }

    fn level(&self, e: &Expr) -> L {
        let value = self.whnf(e);
        let (id, args) = spine(&value);
        match args.as_slice() {
            [n] if id == self.id("Lit") => L::constant(self.natural(n)),
            [x] if id == self.id("Wide") => L::constant(self.digits(x)),
            [p, k] if id == self.id("Atom") => L::param(self.natural(p).try_into().unwrap())
                .add(self.digits(k))
                .unwrap(),
            [a, b] if id == self.id("Max") => self.level(a).max(&self.level(b)),
            _ => panic!("unexpected level {value:?}"),
        }
    }

    fn term(&self, e: &Expr) -> Expr {
        let value = self.whnf(e);
        let (id, args) = spine(&value);
        let t = |e| self.term(e);
        match args.as_slice() {
            [i] if id == self.id("Var") => Var(self.natural(i).try_into().unwrap()),
            [i, ls] if id == self.id("Const") => Const(self.natural(i).try_into().unwrap(), self.levels(ls)),
            [l] if id == self.id("ESort") => Sort(self.level(l)),
            [l] if id == self.id("EEmpty") => Empty(self.level(l)),
            [l] if id == self.id("EUnit") => Unit(self.level(l)),
            [l] if id == self.id("ETriv") => Triv(self.level(l)),
            [a, b] if id == self.id("Pi") => Pi(t(a), t(b)),
            [a, b] if id == self.id("Lam") => Lam(t(a), t(b)),
            [a, b] if id == self.id("App") => App(t(a), t(b)),
            [a, b] if id == self.id("Sigma") => Sigma(t(a), t(b)),
            [a, b, c] if id == self.id("Pair") => Pair(t(a), t(b), t(c)),
            [p] if id == self.id("Fst") => Fst(t(p)),
            [p] if id == self.id("Snd") => Snd(t(p)),
            [a, b, c] if id == self.id("EId") => Id(t(a), t(b), t(c)),
            [a, b] if id == self.id("ERefl") => Refl(t(a), t(b)),
            [] if id == self.id("ENat") => Nat,
            [] if id == self.id("EZero") => Zero,
            [w] if id == self.id("ENatLit") => NatLit(self.digits(w)),
            [n] if id == self.id("ESucc") => Succ(t(n)),
            [m, b, s, n] if id == self.id("ElimNat") => ElimNat(t(m), t(b), t(s), t(n)),
            _ => panic!("unexpected expression {value:?}"),
        }
        .expr()
    }

    fn equation(&self, name: &str) -> (&Expr, &Expr) {
        let entry = self.env.decl(self.id(name)).unwrap();
        assert!(matches!(entry.kind, Kind::Opaque));
        let Id(_, lhs, rhs) = &*entry.ty else {
            panic!("{name}")
        };
        assert!(self.env.def_eq(0, lhs, rhs, FUEL).unwrap(), "{name}");
        (lhs, rhs)
    }

    fn verdict(&mut self, name: &str, expected: Result<(), Error>) {
        self.verdicts[usize::from(expected.is_ok())] += 1;
        let (lhs, rhs) = self.equation(name);
        let (fun, args) = spine(lhs);
        assert_eq!(fun, self.id("check"));
        let [u, term, ty, ctx] = args[..] else {
            panic!("{name}")
        };
        assert_eq!(**ctx, Const(self.id("Closed"), vec![]));
        let decl = Decl::Def {
            univ_params: self.natural(u).try_into().unwrap(),
            ty: self.term(ty),
            body: self.term(term),
            reducible: true,
        };
        let native = Env::default().check_decl(&decl, FUEL).map(|_| ());
        let bytes = wire::encode(&[decl]).unwrap();
        assert_eq!(wire::replay(&bytes, wire::Limits::default()).is_ok(), native.is_ok());
        assert_eq!(native, expected, "{name}");
        let (tag, fields) = spine(rhs);
        match native {
            Ok(()) => {
                assert_eq!(tag, self.id("Ok"));
                assert_eq!(fields[2], ty);
            }
            Err(err) => {
                assert_eq!(tag, self.id("Err"));
                let label = match err {
                    Error::Expected("Pi") => "ExpectedPi",
                    Error::Level => "BadLevel",
                    Error::Mismatch => "Mismatch",
                    other => panic!("{other:?}"),
                };
                assert_eq!(**fields[2], Const(self.id(label), vec![]));
            }
        }
    }

    fn wire_sort(&self) {
        let (lhs, rhs) = self.equation("wire_sort");
        let (fun, args) = spine(lhs);
        assert_eq!(fun, self.id("node"));
        let (cursor, input) = spine(args[1]);
        assert_eq!(cursor, self.id("Input"));
        let mut list = input[0];
        let mut record = Vec::new();
        loop {
            let (id, fields) = spine(list);
            if id == self.id("Nil") {
                break;
            }
            assert_eq!(id, self.id("Cons"));
            record.push(u8::try_from(self.natural(fields[1])).unwrap());
            list = fields[2];
        }
        let (tag, fields) = spine(rhs);
        assert_eq!(tag, self.id("ReadNode"));
        assert_eq!(self.natural(fields[1]), 1);
        let ty = self.term(fields[0]);
        assert_eq!(ty, Sort(L::constant(1)).expr());
        let bytes = wire::encode(&[Decl::Def {
            univ_params: 0,
            ty,
            body: Sort(L::zero()).expr(),
            reducible: true,
        }])
        .unwrap();
        // Skip magic and node count. Sort has a tag, u64 floor and u32 count.
        assert_eq!(record, bytes[8..21]);
    }
}

fn spine(mut e: &Expr) -> (u32, Vec<&Expr>) {
    let mut args = vec![];
    while let App(f, x) = &**e {
        args.push(x);
        e = f;
    }
    args.reverse();
    let Const(id, _) = &**e else {
        panic!("expected constant {e:?}")
    };
    (*id, args)
}

impl Reader<'_> {
    fn corpus(&mut self, label: &str, bytes: &[u8], count: usize, ok: bool) {
        let nodes = u32::from_le_bytes(bytes[4..8].try_into().unwrap());
        eprintln!("{label}: {count} declarations, {nodes} nodes");
        let native = wire::replay(bytes, wire::Limits::default()).is_ok();
        assert_eq!(native, ok, "{label}");
        assert_eq!(lazy::replay(self, bytes), (native, count), "{label}");
        self.verdicts[usize::from(native)] += 1;
    }

    fn file(&mut self, label: &str, bytes: &[u8], expected: bool) {
        let native = wire::replay(bytes, wire::Limits::default()).is_ok();
        assert_eq!(native, expected, "{label}");
        // Cross-check the long-input evaluator on every small file for
        // which the reference kernel also checks a reflexivity proof.
        assert_eq!(lazy::replay(self, bytes).0, native, "{label}");
        // Keep the quoted input below K1's syntax depth limit by naming
        // long suffixes. Reduction still consumes the exact same byte list.
        let ctor = |name| Const(self.id(name), vec![L::zero()]).expr().app(Nat.expr());
        let (mut xs, cons, list) = (ctor("Nil"), ctor("Cons"), ctor("List"));
        for chunk in bytes.rchunks(100) {
            xs = chunk.iter().rev().fold(xs, |tail, &b| {
                cons.app(NatLit(b.into()).expr()).app(tail)
            });
            if chunk.len() == 100 {
                let suffix = Decl::Def {
                    univ_params: 0, ty: list.clone(), body: xs, reducible: true,
                };
                xs = Const(self.env.add(&suffix, FUEL).unwrap().start, vec![]).expr();
            }
        }
        let call = Const(self.id("decode_and_check"), vec![]).expr().app(xs);

        self.verdicts[usize::from(native)] += 1;
        // Ask K1 to admit a proof by reflexivity of the entire wire
        // computation, with the independently replayed bit as its RHS.
        let answer = NatLit(u64::from(native)).expr();
        let theorem = Decl::Def {
            univ_params: 0,
            ty: Id(Nat.expr(), call, answer.clone()).expr(),
            body: Refl(Nat.expr(), answer).expr(),
            reducible: false,
        };
        self.env.check_decl(&theorem, 100_000_000)
            .unwrap_or_else(|e| panic!("{label}: {e:?}"));
    }

    fn budgets(&self) {
        fn sorts(n: u16) -> Vec<u8> {
            let mut bytes = wire::encode(&[]).unwrap();
            bytes.truncate(4);
            bytes.extend(17u32.to_le_bytes());
            for _ in 0..17 {
                bytes.push(2);
                bytes.extend(0u64.to_le_bytes());
                bytes.extend(u32::from(n).to_le_bytes());
                for p in 0..n {
                    bytes.extend(p.to_le_bytes());
                    bytes.extend(0u64.to_le_bytes());
                }
            }
            bytes.extend(0u32.to_le_bytes());
            bytes
        }
        let defaults = wire::Limits::default();
        let large = sorts(60_000);
        assert!(matches!(wire::replay(&large, defaults), Err(Error::Wire)));
        assert!(wire::replay(&large, wire::Limits { offsets: 1_020_000, ..defaults }).is_ok());

        // Scale both evaluators' budgets down to avoid quoting ten million
        // bytes. No declaration refers to any of these canonical Sorts.
        let parity = |bytes: &[u8], elements, offsets, ok| {
            let limits = wire::Limits { elements, offsets, ..defaults };
            let native = wire::replay(bytes, limits).is_ok();
            assert_eq!(native, ok, "{limits:?}");
            assert_eq!(lazy::with_limits(self, bytes, Some(limits)).0, native, "{limits:?}");
        };
        let small = sorts(3);
        parity(&small, 51, 51, true);
        parity(&small, 51, 50, false);
        parity(&small, 50, 51, false);

        // An unused Const's level vector, the declaration, a member,
        // a constructor and its field each spend one element.
        use heather_k1::{CtorDecl, FieldDecl, IndBlock, IndDecl};
        let mut bytes = wire::encode(&[Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0, params: vec![],
            members: vec![IndDecl {
                indices: vec![], sort: L::zero(),
                ctors: vec![CtorDecl {
                    fields: vec![FieldDecl::Plain(Nat.expr())], result_indices: vec![],
                }],
            }],
        })]).unwrap();
        assert_eq!(bytes[8], 25);
        bytes[4..8].copy_from_slice(&2u32.to_le_bytes());
        bytes.splice(9..9, [1, 0, 0, 0, 0, 1, 0, 0, 0].into_iter().chain([0; 12]));
        parity(&bytes, 5, 0, true);
        parity(&bytes, 4, 0, false);
    }

    fn signature_depth(&mut self) {
        use heather_k1::{CtorDecl, FieldDecl, IndBlock, IndDecl};
        // A closed parameter domain gains one level in the family and
        // recursor signatures. All inputs fit the wire depth limit.
        // With a universe argument, native levels also needs room for
        // the motive Pi, the application and the family constant.
        for (univ_params, indices, depth, ok) in [
            (0, 0, 159, true), (0, 0, 160, false),
            (1, 0, 156, true), (1, 0, 157, false), (1, 0, 159, false),
            // Each index adds another Pi and application.
            (1, 1, 154, true), (1, 1, 155, false),
        ] {
            let leaf = if univ_params == 0 { Nat.expr() } else { Sort(L::param(0)).expr() };
            let domain = (1..depth).fold(leaf, |ty, _| Pi(Nat.expr(), ty).expr());
            let block = Decl::IndBlock(IndBlock {
                eta: false,
                univ_params, params: vec![domain],
                members: vec![IndDecl {
                    indices: vec![Nat.expr(); indices], sort: L::zero(), ctors: vec![],
                }],
            });
            let bytes = wire::encode(&[block]).unwrap();
            assert!(wire::decode(&bytes).is_ok());
            if !ok {
                assert!(matches!(wire::replay(&bytes, wire::Limits::default()), Err(Error::Depth)));
            }
            self.corpus(&format!("u={univ_params} indices={indices} domain depth {depth}"), &bytes, 1, ok);
        }
        // A single parameter, state family and seed, then the family
        // application and constant leave 155 frames for its signature.
        for (depth, ok) in [(154, true), (155, false)] {
            let domain = (1..depth).fold(Sort(L::param(0)).expr(), |ty, _| Pi(Nat.expr(), ty).expr());
            let co = Decl::CoInd(heather_k1::CoIndDecl {
                univ_params: 1, params: vec![domain], indices: vec![],
                sort: L::zero(), fields: vec![],
            });
            self.corpus(&format!("Corec domain depth {depth}"), &wire::encode(&[co]).unwrap(), 1, ok);
        }
        // Empty substitutions or universe-closed terms skip the traversal. Otherwise, in the minor,
        // the field Pi, motive app, two ctor apps and ctor constant leave 155 levels for the signature (domain + 1).
        for (univ_params, depth, ok) in [
            (0, 159, true),
            (1, 154, true), (1, 155, false), (1, 156, false),
            (2, 154, true), (2, 155, false),
        ] {
            let leaf = if univ_params == 0 { Nat.expr() } else { Sort(L::param(0)).expr() };
            let domain = (1..depth).fold(leaf, |ty, _| Pi(Nat.expr(), ty).expr());
            let block = Decl::IndBlock(IndBlock {
                eta: false,
                univ_params, params: vec![domain],
                members: vec![IndDecl {
                    indices: vec![], sort: L::zero(),
                    ctors: vec![CtorDecl {
                        fields: vec![FieldDecl::Plain(Nat.expr())], result_indices: vec![],
                    }],
                }],
            });
            let label = format!("u={univ_params} ctor domain depth {depth}");
            let native = Env::default().check_decl(&block, FUEL).map(|_| ());
            assert_eq!(native, if ok { Ok(()) } else { Err(Error::Depth) }, "{label}");
            let bytes = wire::encode(&[block]).unwrap();
            assert!(wire::decode(&bytes).is_ok());
            self.corpus(&label, &bytes, 1, native.is_ok());
        }
        // The recursor reaches native Depth before the family itself
        // exceeds 160 (160 binders followed by Sort).
        for (n, ok) in [(39, true), (40, false), (160, false)] {
            let block = Decl::IndBlock(IndBlock {
                eta: false,
                univ_params: 0, params: vec![],
                members: vec![IndDecl {
                    indices: vec![Nat.expr(); n], sort: L::zero(), ctors: vec![],
                }],
            });
            let bytes = wire::encode(&[block]).unwrap();
            if !ok {
                assert!(matches!(wire::replay(&bytes, wire::Limits::default()), Err(Error::Depth)));
            }
            self.corpus(&format!("{n} Nat indices"), &bytes, 1, ok);
        }
    }

    fn literals(&mut self) {
        let lit = |n| NatLit(n).expr();
        let def = |ty, body| Decl::Def { univ_params: 0, ty, body, reducible: true };
        let equation = |x: Expr, y: Expr| def(
            Id(Nat.expr(), x, y.clone()).expr(), Refl(Nat.expr(), y).expr());
        let elim = |n, base, step| ElimNat(
            Lam(Nat.expr(), Nat.expr()).expr(), lit(base),
            Lam(Nat.expr(), Lam(Nat.expr(), step).expr()).expr(), lit(n),
        ).expr();
        // Conversion of the annotation itself exercises whnf independently
        // of the evaluator for closed equality endpoints.
        let sort = Sort(L::zero()).expr();
        let family = |n| ElimNat(
            Lam(Nat.expr(), sort.clone()).expr(), Nat.expr(),
            Lam(Nat.expr(), Lam(sort.clone(), Unit(L::zero()).expr()).expr()).expr(), lit(n),
        ).expr();
        let max = u64::MAX;
        for (label, decl, ok) in [
            ("literal zero", equation(lit(0), Zero.expr()), true),
            ("literal successor", equation(lit(256), Succ(lit(255)).expr()), true),
            ("literal borrow", equation(Succ(lit(65535)).expr(), lit(65536)), true),
            ("literal max", equation(lit(max), Succ(lit(max - 1)).expr()), true),
            ("literal zero mismatch", equation(lit(1), Zero.expr()), false),
            ("literal successor mismatch", equation(lit(256), Succ(lit(256)).expr()), false),
            ("no successor wrap", equation(Succ(lit(max)).expr(), lit(0)), false),
            ("literal as type", def(lit(0), lit(0)), false),
            ("literal wrong type", def(Unit(L::zero()).expr(), lit(0)), false),
            ("literal base type", def(family(0), lit(3)), true),
            ("literal step type", def(family(256), Triv(L::zero()).expr()), true),
            ("literal wrong branch", def(family(1), lit(3)), false),
            ("literal base", equation(elim(0, 7, Var(1).expr()), lit(7)), true),
            ("literal predecessor", equation(elim(max, 0, Var(1).expr()), lit(max - 1)), true),
            ("literal recursive answer", equation(elim(2, 4, Succ(Var(0).expr()).expr()), lit(6)), true),
            ("literal bad answer", equation(elim(1, 4, Var(0).expr()), lit(5)), false),
        ] {
            self.file(label, &wire::encode(&[decl]).unwrap(), ok);
        }
        // Every eight-byte payload is valid. A ninth byte is outside
        // the field and must not be silently truncated to a u64.
        let mut bytes = wire::encode(&[def(Nat.expr(), lit(0x0807060504030201))]).unwrap();
        assert_eq!(&bytes[8..18], &[25, 28, 1, 2, 3, 4, 5, 6, 7, 8]);
        self.file("truncated literal", &bytes[..17], false);
        bytes.insert(18, 1);
        self.file("overlong literal", &bytes, false);
    }

    fn paths_and_squash(&mut self) {
        let n = Nat.expr();
        let z = Zero.expr();
        let one = Succ(z.clone()).expr();
        let v = Var(0).expr();
        let s = Sort(L::zero()).expr();
        let empty = Empty(L::zero()).expr();
        let path = |x, y| Id(n.clone(), x, y).expr();
        let refl = Refl(n.clone(), z.clone()).expr();
        let motive = |dom, cod| Lam(n.clone(), Lam(dom, cod).expr()).expr();
        let family = motive(path(z.clone(), v.clone()), n.clone());
        let j = |m, b, p| J(m, b, p).expr();
        let mut case = |label: &str, ty, body, ok| {
            let d = Decl::Def { univ_params: 0, ty, body, reducible: true };
            self.file(label, &wire::encode(&[d]).unwrap(), ok);
        };
        case("Id formation", s.clone(), path(z.clone(), one.clone()), true);
        case("Id endpoint", s.clone(), path(z.clone(), n.clone()), false);
        case("Refl mismatch", path(z.clone(), one.clone()), refl.clone(), false);
        case("Refl witness", path(z.clone(), z.clone()), Refl(n.clone(), n.clone()).expr(), false);
        let computed = j(family.clone(), z.clone(), refl.clone());
        case("J iota", path(computed.clone(), z.clone()), refl.clone(), true);
        case("J unequal", path(computed, one.clone()), refl.clone(), false);
        case("J proof", n.clone(), j(family.clone(), z.clone(), z.clone()), false);
        case("J branch", n.clone(), j(family.clone(), n.clone(), refl.clone()), false);
        case("J loops only", n.clone(), j(motive(path(z.clone(), z.clone()), n.clone()),
            z.clone(), refl.clone()), false);
        case("J non-family", n.clone(), j(motive(path(z.clone(), v.clone()), z.clone()),
            z.clone(), refl.clone()), false);
        case("J universe", Sort(L::constant(1)).expr(),
            j(motive(path(z.clone(), v.clone()), s.clone()), n.clone(), refl.clone()), false);
        // Abstract over y and p. The result family mentions both.
        let dom = path(z.clone(), v.clone());
        let cod = Id(path(z.clone(), Var(1).expr()), v.clone(), v.clone()).expr();
        let branch = Refl(path(z.clone(), z.clone()), refl).expr();
        case("dependent J", Pi(n.clone(), Pi(dom.clone(), cod.clone()).expr()).expr(),
            Lam(n.clone(), Lam(dom.clone(), j(motive(dom, cod), branch, v.clone())).expr()).expr(), true);

        let sq = Squash(n.clone()).expr();
        let pack = |x| MkSquash(n.clone(), x).expr();
        let packed = pack(z.clone());
        let m = Lam(sq.clone(), n.clone()).expr();
        let b = Lam(n.clone(), pack(v.clone())).expr();
        let elim = |m, b, p| ElimSquash(m, b, p).expr();
        case("Squash sort", s.clone(), sq.clone(), true);
        case("Squash universe", Sort(L::constant(1)).expr(), sq.clone(), false);
        case("Squash non-type", s, Squash(z.clone()).expr(), false);
        case("Squash::mk witness", sq.clone(), pack(n.clone()), false);
        case("Squash irrelevance", Id(sq.clone(), packed.clone(), pack(one)).expr(),
            Refl(sq.clone(), packed.clone()).expr(), true);
        case("ElimSquash", sq.clone(), elim(m.clone(), b.clone(), packed.clone()), true);
        case("unwrapped result", n.clone(), elim(m.clone(), b.clone(), packed.clone()), false);
        case("unwrapped branch", sq.clone(), elim(m.clone(), Lam(n.clone(), v.clone()).expr(), packed.clone()), false);
        case("wrong domain", sq.clone(), elim(Lam(n.clone(), n.clone()).expr(), b.clone(), packed.clone()), false);
        case("wrong proof", sq.clone(), elim(m, b, z), false);
        case("Unsquash Nat", n, UnsquashEmpty(packed).expr(), false);
        case("Unsquash Empty", Pi(Squash(empty.clone()).expr(), empty.clone()).expr(),
            Lam(Squash(empty).expr(), UnsquashEmpty(v).expr()).expr(), true);
    }

    fn observations(&mut self) {
        use heather_k1::{CoIndDecl, FieldDecl::{Plain, Rec}};
        let def = |ty, body| Decl::Def { univ_params: 0, ty, body, reducible: true };
        let n = Nat.expr();
        let z = Zero.expr();
        let v = |i| Var(i).expr();
        let c = |i| Const(i, vec![]).expr();
        let next = |member, tele, indices| Rec { member, tele, indices };
        let block = |fields| Decl::CoInd(CoIndDecl {
            univ_params: 0, params: vec![], indices: vec![], sort: L::zero(), fields,
        });
        let stream = block(vec![Plain(n.clone()), next(0, vec![], vec![])]);
        let mut case = |label: &str, ds: Vec<Decl>, ok| {
            self.file(label, &wire::encode(&ds).unwrap(), ok);
        };
        let id = Lam(n.clone(), v(0)).expr();
        let inc = Lam(n.clone(), Succ(v(0)).expr()).expr();
        let build = Const(3, vec![L::zero()]).expr().app(n.clone()).app(id.clone()).app(inc);
        let stream_value = build.app(z.clone());
        let second = c(1).app(c(2).app(stream_value.clone()));
        let proof = |x, y: Expr| def(Id(n.clone(), x, y.clone()).expr(), Refl(n.clone(), y).expr());
        case("Corec", vec![stream.clone(), def(c(0), stream_value)], true);
        case("Out tail head", vec![stream.clone(), proof(second.clone(), Succ(z.clone()).expr())], true);
        case("Out wrong value", vec![stream.clone(), proof(second, z.clone())], false);
        case("Out target", vec![stream.clone(), def(n.clone(), c(1).app(z.clone()))], false);
        case("Corec state", vec![stream.clone(), def(c(0), build.app(n.clone()))], false);
        case("Corec universe", vec![stream.clone(), def(c(0), c(3).app(n.clone()).app(id.clone())
            .app(id).app(z.clone()))], false);
        case("Corec step", vec![stream, def(c(0), Const(3, vec![L::zero()]).expr()
            .app(n.clone()).app(z.clone()))], false);
        case("nonzero member", vec![block(vec![next(1, vec![], vec![])])], false);
        case("index arity", vec![block(vec![next(0, vec![], vec![z.clone()])])], false);
        case("large field", vec![block(vec![Plain(Sort(L::zero()).expr())])], false);
        case("pending family", vec![block(vec![Plain(c(0))])], false);
        case("independent fields", vec![block(vec![Plain(n.clone()), Plain(v(0))])], false);
        // Tree(A, i) with value : A and child : (j : Nat) -> Tree(A, j).
        let tree = Decl::CoInd(CoIndDecl {
            univ_params: 1, params: vec![Sort(L::param(0)).expr()], indices: vec![n.clone()],
            sort: L::param(0), fields: vec![Plain(v(1)), next(0, vec![n.clone()], vec![v(0)])],
        });
        let step = |body| Lam(n.clone(), Lam(n.clone(), body).expr()).expr();
        let root = Const(3, vec![L::zero(), L::zero()]).expr().app(n.clone())
            .app(Lam(n.clone(), n.clone()).expr()).app(step(v(0)))
            .app(step(Lam(n.clone(), v(0)).expr())).app(z.clone()).app(z.clone());
        let out = |i| Const(i, vec![L::zero()]).expr().app(n.clone());
        let one = Succ(z.clone()).expr();
        let child = out(2).app(z.clone()).app(root).app(one.clone());
        case("indexed child", vec![tree, proof(out(1).app(one.clone()).app(child), one)], true);
    }

    fn extended(&mut self) {
        use heather_k1::{CtorDecl, FieldDecl::{Plain, Rec}, IndBlock, IndDecl};
        let def = |ty, body| Decl::Def { univ_params: 0, ty, body, reducible: true };
        let poly = |univ_params, ty, body| Decl::Def { univ_params, ty, body, reducible: true };
        let c = |i| Const(i, vec![]).expr();
        let v = |i| Var(i).expr();
        let n = Nat.expr();
        let z = Zero.expr();
        let one = Succ(z.clone()).expr();
        let u = L::param(0);
        let s = Sort(u.clone()).expr();
        let id = poly(1, Pi(s.clone(), Pi(v(0), v(1)).expr()).expr(),
            Lam(s.clone(), Lam(v(0), v(0)).expr()).expr());
        let mut case = |label: &str, ds: Vec<Decl>, ok| {
            self.file(label, &wire::encode(&ds).unwrap(), ok);
        };
        for level in [0, 1, 256] {
            let l = L::constant(level);
            let a = Unit(l.clone()).expr();
            let x = Triv(l.clone()).expr();
            let app = Const(0, vec![l]).expr().app(a.clone()).app(x.clone());
            case(&format!("id at {level}"), vec![id.clone(), def(a.clone(), app.clone())], true);
            case(&format!("delta id at {level}"), vec![id.clone(), def(
                Id(a.clone(), app, x.clone()).expr(), Refl(a, x).expr())], true);
        }
        for (label, ls) in [
            ("missing level", vec![]),
            ("extra level", vec![L::zero(), L::zero()]),
            ("free level argument", vec![u.clone()]),
            ("wrong level", vec![L::constant(1)]),
        ] {
            case(label, vec![id.clone(), def(n.clone(),
                Const(0, ls).expr().app(n.clone()).app(z.clone()))], false);
        }
        case("open instantiation", vec![id, poly(1, Unit(u.clone()).expr(),
            Const(0, vec![u.clone()]).expr().app(Unit(u.clone()).expr()).app(Triv(u.clone()).expr()))], true);
        case("sort u in u", vec![poly(1, s.clone(), s.clone())], false);
        case("sort u in succ u", vec![poly(1, Sort(u.succ().unwrap()).expr(), s)], true);
        case("out of range", vec![poly(1, Unit(L::param(1)).expr(), Triv(L::param(1)).expr())], false);
        let max = u.add(255).unwrap().max(&L::param(1).add(256).unwrap());
        let high = poly(2, Unit(max.clone()).expr(), Triv(max).expr());
        for (label, a, b, result, ok) in [
            ("max carry", 2, 0, 257, true), ("max right", 0, 10, 266, true),
            ("max mismatch", 2, 0, 256, false), ("offset overflow", u64::MAX, 0, 256, false),
        ] {
            case(label, vec![high.clone(), def(Unit(L::constant(result)).expr(),
                Const(0, vec![L::constant(a), L::constant(b)]).expr())], ok);
        }

        let ctor = |fields, result_indices| CtorDecl { fields, result_indices };
        let member = |indices, ctors| IndDecl { indices, sort: L::zero(), ctors };
        let block = |members| Decl::IndBlock(IndBlock { eta: false, univ_params: 0, params: vec![], members });
        let rec = |member, indices| Rec { member, tele: vec![], indices };
        // Length-indexed unary chains. The step receives the predecessor,
        // its chain and the recursive answer at that predecessor.
        let chain = block(vec![member(vec![n.clone()], vec![
            ctor(vec![], vec![z.clone()]),
            ctor(vec![Plain(n.clone()), rec(0, vec![v(0)])], vec![Succ(v(1)).expr()]),
        ])]);
        let value = c(2).app(z.clone()).app(c(1));
        let motive = Lam(n.clone(), Lam(c(0).app(v(0)), n.clone()).expr()).expr();
        let step = Lam(n.clone(), Lam(c(0).app(v(0)),
            Lam(n.clone(), Succ(v(0)).expr()).expr()).expr()).expr();
        let elim = |m, b, f, ix, x| Const(3, vec![L::zero()]).expr()
            .app(m).app(b).app(f).app(ix).app(x);
        let run = |ix, x| elim(motive.clone(), z.clone(), step.clone(), ix, x);
        let proof = |a, b: Expr| def(Id(n.clone(), a, b.clone()).expr(), Refl(n.clone(), b).expr());
        for (label, d, ok) in [
            ("indexed ctor", def(c(0).app(one.clone()), value.clone()), true),
            ("wrong ctor index", def(c(0).app(z.clone()), value.clone()), false),
            ("bad index type", def(c(0).app(n.clone()), c(1)), false),
            ("elim base type", def(n.clone(), run(z.clone(), c(1))), true),
            ("iota base", proof(run(z.clone(), c(1)), z.clone()), true),
            ("iota step", proof(run(one.clone(), value.clone()), one.clone()), true),
            ("iota mismatch", proof(run(one.clone(), value.clone()), z.clone()), false),
            ("wrong major index", def(n.clone(), run(z.clone(), value)), false),
            ("wrong motive", def(n.clone(), elim(Lam(n.clone(), n.clone()).expr(),
                z.clone(), step.clone(), z.clone(), c(1))), false),
            ("wrong base", def(n.clone(), elim(motive.clone(), n.clone(),
                step.clone(), z.clone(), c(1))), false),
            ("wrong minor", def(n.clone(), elim(motive.clone(), z.clone(),
                z.clone(), z.clone(), c(1))), false),
        ] {
            case(label, vec![chain.clone(), d], ok);
        }
        for (label, bad) in [
            ("large index", member(vec![Sort(L::zero()).expr()], vec![])),
            ("missing result", member(vec![n.clone()], vec![ctor(vec![], vec![])])),
            ("bad result", member(vec![n.clone()], vec![ctor(vec![], vec![n.clone()])])),
            ("missing rec index", member(vec![n.clone()], vec![ctor(vec![rec(0, vec![])], vec![z.clone()])])),
            ("wrong rec index", member(vec![n.clone()], vec![ctor(vec![rec(0, vec![n.clone()])], vec![z.clone()])])),
            ("negative", member(vec![], vec![ctor(vec![Plain(Pi(c(0), n.clone()).expr())], vec![])])),
            ("child dependency", member(vec![], vec![ctor(vec![rec(0, vec![]),
                Plain(Id(c(0), v(0), v(0)).expr())], vec![])])),
        ] {
            case(label, vec![block(vec![bad])], false);
        }

        // Polymorphic equality with one uniform type, two indices and
        // a motive depending on both endpoints.
        let eq = Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 1, params: vec![Sort(u.clone()).expr()],
            members: vec![IndDecl {
                indices: vec![v(0), v(1)], sort: u.clone(),
                ctors: vec![ctor(vec![Plain(v(0))], vec![v(0), v(0)])],
            }],
        });
        let eq_at = |i| Const(i, vec![L::zero()]).expr().app(n.clone());
        let refl = eq_at(1).app(z.clone());
        let eq_m = Lam(n.clone(), Lam(n.clone(), Lam(eq_at(0).app(v(1)).app(v(0)),
            Id(n.clone(), v(2), v(1)).expr()).expr()).expr()).expr();
        let eq_minor = Lam(n.clone(), Refl(n.clone(), v(0)).expr()).expr();
        let eq_elim = Const(2, vec![L::zero(), L::zero()]).expr().app(n.clone())
            .app(eq_m).app(eq_minor).app(z.clone()).app(z.clone()).app(refl.clone());
        let zz = Id(n.clone(), z.clone(), z.clone()).expr();
        let rz = Refl(n.clone(), z.clone()).expr();
        case("dependent equality motive", vec![eq.clone(), def(zz.clone(), eq_elim.clone())], true);
        case("equality iota", vec![eq.clone(), def(Id(zz.clone(), eq_elim, rz.clone()).expr(),
            Refl(zz, rz).expr())], true);
        case("unequal indices", vec![eq, def(eq_at(0).app(z.clone()).app(one.clone()), refl)], false);

        // A recursive function field induces a function-valued IH.
        let tree = block(vec![member(vec![], vec![
            ctor(vec![], vec![]),
            ctor(vec![Rec { member: 0, tele: vec![n.clone()], indices: vec![] }], vec![]),
        ])]);
        let tree_m = Lam(c(0), n.clone()).expr();
        let branch = Lam(Pi(n.clone(), c(0)).expr(), Lam(Pi(n.clone(), n.clone()).expr(),
            Succ(v(0).app(z.clone())).expr()).expr()).expr();
        let node = c(2).app(Lam(n.clone(), c(1)).expr());
        let fold_tree = Const(3, vec![L::zero()]).expr().app(tree_m).app(z.clone())
            .app(branch).app(node);
        case("function field iota", vec![tree, proof(fold_tree, one.clone())], true);

        // Even and Odd share both motives and all three minor premises.
        let parity = block(vec![
            member(vec![n.clone()], vec![ctor(vec![], vec![z.clone()]),
                ctor(vec![Plain(n.clone()), rec(1, vec![v(0)])], vec![Succ(v(1)).expr()])]),
            member(vec![n.clone()], vec![
                ctor(vec![Plain(n.clone()), rec(0, vec![v(0)])], vec![Succ(v(1)).expr()])]),
        ]);
        let odd = c(4).app(z.clone()).app(c(2));
        let even = c(3).app(one.clone()).app(odd.clone());
        let two = Succ(one.clone()).expr();
        let odd_m = Lam(n.clone(), Lam(c(1).app(v(0)), n.clone()).expr()).expr();
        let even_step = Lam(n.clone(), Lam(c(1).app(v(0)),
            Lam(n.clone(), Succ(v(0)).expr()).expr()).expr()).expr();
        let fold = |i| Const(i, vec![L::zero()]).expr().app(motive.clone())
            .app(odd_m.clone()).app(z.clone()).app(even_step.clone()).app(step.clone());
        for (label, d, ok) in [
            ("mutual even", def(c(0).app(two.clone()), even.clone()), true),
            ("mutual odd", def(c(1).app(one.clone()), odd.clone()), true),
            ("mutual mismatch", def(c(0).app(one.clone()), odd.clone()), false),
            ("odd iota", proof(fold(6).app(one.clone()).app(odd.clone()), one.clone()), true),
            ("even iota", proof(fold(5).app(two.clone()).app(even), two), true),
            ("wrong recursor", def(n, fold(5).app(one).app(odd)), false),
        ] {
            case(label, vec![parity.clone(), d], ok);
        }
    }

    fn files(&mut self) {
        use heather_k1::{
            CtorDecl, FieldDecl::{Plain, Rec}, IndBlock, IndDecl,
        };
        let def = |ty, body| Decl::Def { univ_params: 0, ty, body, reducible: true };
        let c = |i| Const(i, vec![]).expr();
        let n = Nat.expr();
        let z = Zero.expr();
        let v = Var(0).expr();
        let s = Sort(L::zero()).expr();
        let inc = def(
            Pi(n.clone(), n.clone()).expr(),
            Lam(n.clone(), Succ(v).expr()).expr(),
        );
        let use_inc = def(n.clone(), c(0).app(z.clone()));
        let one = c(1);
        let proof = def(
            Id(n.clone(), one.clone(), one.clone()).expr(),
            Refl(n.clone(), one).expr(),
        );
        let color = Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0, params: vec![],
            members: vec![IndDecl {
                indices: vec![], sort: L::zero(),
                ctors: vec![CtorDecl { fields: vec![], result_indices: vec![] }; 2],
            }],
        });
        let record = Decl::IndBlock(IndBlock {
            eta: true, univ_params: 0, params: vec![],
            members: vec![IndDecl {
                indices: vec![], sort: L::zero(),
                ctors: vec![CtorDecl {
                    fields: vec![Plain(n.clone()), Plain(Id(n.clone(), Var(0).expr(), Var(0).expr()).expr())],
                    result_indices: vec![],
                }],
            }],
        });
        let x = Var(0).expr();
        let rebuilt = c(1).app(c(2).app(x.clone())).app(c(3).app(x.clone()));
        let eta = def(Pi(c(0), Id(c(0), x.clone(), rebuilt).expr()).expr(),
            Lam(c(0), Refl(c(0), x).expr()).expr());
        self.file("dependent struct eta", &wire::encode(&[record, eta]).unwrap(), true);
        let mut bad = color.clone();
        let Decl::IndBlock(b) = &mut bad else { unreachable!() };
        b.eta = true;
        self.file("multiple eta constructors", &wire::encode(&[bad]).unwrap(), false);
        let quoted = |name| self.term(&Const(self.id(name), vec![]).expr());
        let sort = |i| Sort(L::constant(i)).expr();
        let unit = |i| Unit(L::constant(i)).expr();
        let triv = |i| Triv(L::constant(i)).expr();
        let package = quoted("package");
        let choice = |fields: Vec<Expr>| Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![s.clone()],
            members: vec![IndDecl {
                indices: vec![],
                sort: L::zero(),
                ctors: vec![
                    CtorDecl { fields: vec![], result_indices: vec![] },
                    CtorDecl { fields: vec![Plain(Var(0).expr())], result_indices: vec![] },
                    CtorDecl {
                        fields: fields.into_iter().map(Plain).collect(),
                        result_indices: vec![],
                    },
                ],
            }],
        });
        let list = |member| Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![s.clone()],
            members: vec![IndDecl {
                indices: vec![],
                sort: L::zero(),
                ctors: vec![
                    CtorDecl { fields: vec![], result_indices: vec![] },
                    CtorDecl {
                        fields: vec![
                            Plain(Var(0).expr()),
                            Rec { member, tele: vec![], indices: vec![] },
                        ],
                        result_indices: vec![],
                    },
                ],
            }],
        });
        let dependent = Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![s.clone(), Var(0).expr()],
            members: vec![IndDecl {
                indices: vec![],
                sort: L::constant(256),
                ctors: vec![CtorDecl {
                    fields: vec![Plain(unit(256))], result_indices: vec![],
                }],
            }],
        });
        let either = choice(vec![Var(0).expr(), Var(1).expr()]);
        let target = c(0).app(n.clone());
        let value = c(3).app(n.clone()).app(z.clone()).app(z.clone());
        for (label, ds, ok) in [
            ("dependent parameters", vec![dependent, def(c(0).app(n.clone()).app(z.clone()),
                c(1).app(n.clone()).app(z.clone()).app(triv(256)))], true),
            ("max unit", vec![def(unit(u64::MAX), triv(u64::MAX))], true),
            ("max global", vec![def(n.clone(), c(u32::MAX))], false),
            ("wide variable", vec![def(n.clone(), Var(256).expr())], false),
            ("Sort 256", vec![def(sort(257), sort(256))], true),
            ("carry", vec![def(sort(256), sort(255))], true),
            ("high floor", vec![def(sort(1 << 56), sort((1 << 56) - 1))], true),
            ("high mismatch", vec![def(sort(257), sort(0))], false),
            ("overflow", vec![def(sort(0), sort(u64::MAX))], false),
            ("unit", vec![def(unit(256), triv(256)), def(unit(256), c(0))], true),
            ("wrong unit", vec![def(unit(256), triv(0))], false),
            ("empty", vec![def(sort(256), Empty(L::constant(256)).expr())], true),
            ("wrong empty", vec![def(sort(0), Empty(L::constant(256)).expr())], false),
            ("projections", vec![
                def(s.clone(), Fst(package.clone()).expr()),
                def(n.clone(), Snd(package).expr()),
            ], true),
            ("bad pair", vec![def(Sigma(n.clone(), n.clone()).expr(),
                Pair(Sigma(n.clone(), n.clone()).expr(), z.clone(), n.clone()).expr())], false),
            ("bad sigma", vec![def(s.clone(), Sigma(n.clone(), z.clone()).expr())], false),
            ("bad first", vec![def(n.clone(), Fst(z.clone()).expr())], false),
            ("bad second", vec![def(n.clone(), Snd(z.clone()).expr())], false),
            ("nat induction", vec![def(quoted("add_type"), quoted("add"))], true),
            ("bad step", vec![def(n.clone(), ElimNat(
                Lam(n.clone(), n.clone()).expr(), z.clone(), z.clone(), z.clone(),
            ).expr())], false),
            ("list", vec![list(0), def(target.clone(),
                c(2).app(n.clone()).app(z.clone()).app(c(1).app(n.clone())))], true),
            ("bad recursive member", vec![list(1)], false),
            ("bad tail", vec![list(0), def(target.clone(),
                c(2).app(n.clone()).app(z.clone()).app(z.clone()))], false),
            ("choice", vec![either.clone(), def(target.clone(), value),
                def(target.clone(), c(5))], true),
            ("wrong field", vec![either.clone(),
                def(target.clone(), c(2).app(n.clone()).app(n.clone()))], false),
            ("recursor slot", vec![either, def(target, c(4))], false),
            ("large field", vec![choice(vec![s.clone()])], false),
            ("recursive plain field", vec![choice(vec![c(0).app(n.clone())])], false),
            ("unbound field", vec![choice(vec![Var(1).expr()])], false),
            ("zero", vec![def(n.clone(), z.clone())], true),
            ("succ", vec![def(n.clone(), Succ(z.clone()).expr())], true),
            ("type", vec![def(s.clone(), n.clone())], true),
            ("universe", vec![def(Sort(L::constant(1)).expr(), s.clone())], true),
            ("increment", vec![inc.clone(), use_inc, proof], true),
            ("enum", vec![color.clone(), def(c(0), c(2)), def(c(0), c(4))], true),
            ("bad constructor", vec![color, def(c(0), c(3))], false),
            ("bad succ", vec![def(n.clone(), Succ(n.clone()).expr())], false),
            ("bad body", vec![def(n.clone(), n.clone())], false),
            ("free variable", vec![def(n.clone(), Var(0).expr())], false),
            ("unknown", vec![def(n.clone(), c(1))], false),
            ("self", vec![def(n.clone(), c(0))], false),
            ("bad argument", vec![inc, def(n.clone(), c(0).app(n.clone()))], false),
            ("bad annotation", vec![def(z.clone(), z.clone())], false),
            ("sort in sort", vec![def(s.clone(), s)], false),
            ("fake K", vec![def(quoted("k_type"), quoted("fake_k"))], false),
        ] {
            self.file(label, &wire::encode(&ds).unwrap(), ok);
        }

        // Noncanonical sparse levels are wire errors, even without a root.
        for (label, p, q, offset, ok) in [
            ("ordered offsets", 0u16, 1u16, 1u64, true),
            ("duplicate parameter", 0, 0, 1, false),
            ("unsorted parameters", 1, 0, 1, false),
            ("reserved parameter", 0, u16::MAX, 1, false),
            ("offset above floor", 0, 1, 2, false),
        ] {
            let mut bytes = wire::encode(&[]).unwrap();
            bytes.truncate(4);
            bytes.extend(1u32.to_le_bytes());
            bytes.push(2);
            bytes.extend(1u64.to_le_bytes());
            bytes.extend(2u32.to_le_bytes());
            for i in [p, q] {
                bytes.extend(i.to_le_bytes());
                bytes.extend(offset.to_le_bytes());
            }
            bytes.extend(0u32.to_le_bytes());
            self.file(label, &bytes, ok);
        }

        // A valid backward reference with a nonzero second byte, using
        // unreferenced Nat nodes to keep expression depth constant.
        let mut wide = wire::encode(&[def(n.clone(), z.clone())]).unwrap();
        wide.splice(8..8, [25; 256]);
        wide[4..8].copy_from_slice(&258u32.to_le_bytes());
        let end = wide.len();
        wide[end - 9..end - 5].copy_from_slice(&256u32.to_le_bytes());
        wide[end - 5..end - 1].copy_from_slice(&257u32.to_le_bytes());
        self.file("wide table", &wide, true);

        // No declaration reaches this chain. Even unused nodes count toward MAX_DEPTH.
        for (depth, ok) in [(160u32, true), (161, false)] {
            let mut chain = wire::encode(&[]).unwrap();
            chain.truncate(4);
            chain.extend(depth.to_le_bytes());
            chain.push(26); // Zero
            for child in 0..depth - 1 {
                chain.push(27); // Succ
                chain.extend(child.to_le_bytes());
            }
            chain.extend(0u32.to_le_bytes());
            assert_eq!(wire::decode(&chain).is_ok(), ok);
            self.file(&format!("unused chain depth {depth}"), &chain, ok);
        }

        // A syntactically valid DAG can contain unresolved Var and Const
        // indices when no checked declaration reaches those nodes.
        let mut unused = wire::encode(&[]).unwrap();
        unused[4..8].copy_from_slice(&2u32.to_le_bytes());
        unused.splice(8..8, [0, 255, 255, 255, 255, 1, 255, 255, 255, 255, 0, 0, 0, 0]);
        self.file("unused u32 indices", &unused, true);

        let mut many = vec![def(n.clone(), z.clone()); 256];
        many.push(def(unit(0), triv(0)));
        many.push(def(unit(0), c(256)));
        self.file("wide globals", &wire::encode(&many).unwrap(), true);

        // Mutate a real file with three nodes (Nat, Zero, Succ(1)).
        let bytes = wire::encode(&[def(n, Succ(z).expr())]).unwrap();
        assert_eq!(&bytes[8..15], &[25, 26, 27, 1, 0, 0, 0]);
        self.file("truncated", &bytes[..bytes.len() - 1], false);
        for (label, offset, value) in [
            ("magic", 0, 0),
            ("version", 3, 1),
            ("oversized node count", 7, 1),
            ("oversized declaration count", 18, 1),
            ("oversized reference", 14, 1),
            ("node tag", 10, 255),
            ("cycle", 11, 2),
            ("forward reference", 11, 3),
            ("high byte", 12, 1),
            ("declaration count", 15, 2),
            ("declaration tag", 19, 255),
            ("dangling body", 26, 3),
            ("reducibility flag", 30, 2),
        ] {
            let mut bad = bytes.clone();
            bad[offset] = value;
            self.file(label, &bad, false);
        }
        let mut trailing = bytes;
        trailing.push(0);
        self.file("trailing", &trailing, false);
    }
}

// The reference reducer substitutes syntax and caps pending eliminators
// at 4096. For the long byte stream run the same checked K1 definitions
// by call-by-need, sharing closures for list tails and recursive answers.
// Only the executable fragment is needed: no type checking or wire rules
// live here. Types and universe arguments are never scrutinized.
mod lazy {
    use super::*;
    use std::{cell::RefCell, rc::Rc};

    #[derive(Clone)]
    struct Value(Rc<RefCell<Term>>);
    #[derive(Clone)]
    enum Term {
        Code(Expr, Rc<Vec<Value>>),
        Apply(Value, Value),
        Data(u32, Vec<Value>),
        Number(u64),
    }
    use Term::*;

    impl Term {
        fn value(self) -> Value { Value(Rc::new(RefCell::new(self))) }
    }
    impl Value {
        fn delay(e: &Expr, locals: &Rc<Vec<Self>>) -> Self {
            match &**e {
                Var(i) => locals[locals.len() - 1 - *i as usize].clone(),
                NatLit(n) => Number(*n).value(),
                _ => Code(e.clone(), locals.clone()).value(),
            }
        }
    }

    struct Machine<'a> {
        env: &'a Env,
        arithmetic: Vec<Option<&'static str>>,
        bools: [u32; 2],
        rule: u32,
        cache: RefCell<std::collections::HashMap<(usize, u64), (Value, Term)>>,
        declaration: u32,
        progress: std::cell::Cell<usize>,
    }

    impl Machine<'_> {
        fn number(&self, v: &Value) -> u64 {
            let Number(n) = self.force(v) else { panic!("expected Nat") };
            n
        }

        fn force(&self, v: &Value) -> Term {
            let code = v.0.borrow().clone();
            if matches!(code, Number(_) | Data(..)) { return code }
            let result = self.run(code);
            *v.0.borrow_mut() = result.clone();
            result
        }

        fn unfold(&self, id: u32, body: &Expr, args: &mut Vec<Value>) -> Term {
            if id == self.declaration {
                self.progress.set(self.progress.get() + 1);
            }
            if id == self.rule {
                // Memoize rule_of on the immutable signature and index.
                // Retain the signature to prevent pointer reuse.
                let g = args.pop().unwrap();
                let index = args.pop().unwrap();
                let key = (Rc::as_ptr(&g.0) as usize, self.number(&index));
                if let Some((_, value)) = self.cache.borrow().get(&key) {
                    return value.clone();
                }
                let start = Code(body.clone(), Rc::default()).value();
                let value = self.run(Apply(Apply(start, g.clone()).value(), index));
                self.cache.borrow_mut().insert(key, (g, value.clone()));
                return value;
            }
            // Accelerate elementary Nat folds on counters and bytes. Object
            // numerals remain K1 Digits throughout decoding and conversion.
            let Some(op) = self.arithmetic[id as usize] else {
                return Code(body.clone(), Rc::default());
            };
            let a = self.number(&args.pop().unwrap());
            let b = self.number(&args.pop().unwrap());
            match op {
                "plus" => Number(a + b),
                "subtract" => Number(a.saturating_sub(b)),
                "larger" => Number(a.max(b)),
                "same" | "byte_eq" => Data(self.bools[usize::from(a == b)], vec![]),
                "le" | "at_most" => Data(self.bools[usize::from(a <= b)], vec![]),
                _ => unreachable!(),
            }
        }

        fn run(&self, mut code: Term) -> Term {
            let mut args: Vec<Value> = Vec::new();
            loop {
                let (e, mut locals) = match code {
                    Apply(f, x) => {
                        args.push(x);
                        code = f.0.borrow().clone();
                        continue;
                    }
                    Code(e, locals) => (e, locals),
                    Data(i, mut values) => {
                        values.extend(args.into_iter().rev());
                        return Data(i, values);
                    }
                    Number(_) => {
                        assert!(args.is_empty());
                        return code;
                    }
                };
                let delay = |t| Value::delay(t, &locals);
                code = match &*e {
                    Var(_) => delay(&e).0.borrow().clone(),
                    App(f, x) => {
                        args.push(delay(x));
                        Code(f.clone(), locals)
                    }
                    Lam(_, body) => {
                        Rc::make_mut(&mut locals).push(args.pop().unwrap());
                        Code(body.clone(), locals)
                    }
                    Zero => Number(0),
                    NatLit(n) => Number(*n),
                    Succ(x) => Number(self.number(&delay(x)) + 1),
                    ElimNat(m, b, s, n) => match self.number(&delay(n)) {
                        0 => Code(b.clone(), locals),
                        k => {
                            args.push(Code(ElimNat(m.clone(), b.clone(), s.clone(),
                                NatLit(k - 1).expr()).expr(), locals.clone()).value());
                            args.push(Number(k - 1).value());
                            Code(s.clone(), locals)
                        }
                    },
                    Const(i, _) => match &self.env.decl(*i).unwrap().kind {
                        Kind::Def(body) => self.unfold(*i, body, &mut args),
                        Kind::Ctor { .. } => return Data(*i, args.into_iter().rev().collect()),
                        Kind::Rec { params, prefix, indices, .. } => {
                            assert_eq!(*indices, 0);
                            // The checker itself uses unindexed inductives with
                            // direct recursive fields. Push IHs then fields in
                            // reverse order so the minor receives fields first.
                            let prefix_args = args.split_off(args.len() - prefix);
                            let Data(ctor, values) = self.force(&args.pop().unwrap()) else {
                                panic!("expected constructor")
                            };
                            let Kind::Ctor { rec, minor, fields } = &self.env.decl(ctor).unwrap().kind
                                else { unreachable!() };
                            assert_eq!(rec, i);
                            let actual = &values[*params..];
                            assert_eq!(actual.len(), fields.len());
                            for (field, x) in fields.iter().zip(actual).rev() {
                                if let heather_k1::FieldDecl::Rec { member, tele, indices } = field {
                                    assert!(*member == 0 && tele.is_empty() && indices.is_empty());
                                    let ih = prefix_args.iter().rev().fold(Code(e.clone(), Rc::default()),
                                        |f, a| Apply(f.value(), a.clone()));
                                    args.push(Apply(ih.value(), x.clone()).value());
                                }
                            }
                            args.extend(actual.iter().rev().cloned());
                            prefix_args[prefix - 1 - minor].0.borrow().clone()
                        }
                        _ => panic!("non-executable global {i}"),
                    },
                    _ => panic!("non-executable term {e:?}"),
                };
            }
        }
    }

    pub(super) fn replay(reader: &Reader<'_>, bytes: &[u8]) -> (bool, usize) {
        with_limits(reader, bytes, None)
    }

    fn machine<'a>(reader: &'a Reader<'_>) -> Machine<'a> {
        let mut arithmetic = vec![None; reader.env.len()];
        for op in ["plus", "subtract", "larger", "same", "byte_eq", "le", "at_most"] {
            arithmetic[reader.id(op) as usize] = Some(op);
        }
        Machine {
            env: reader.env, arithmetic,
            bools: [reader.id("False"), reader.id("True")],
            rule: reader.id("rule_of"), cache: Default::default(),
            declaration: reader.id("declaration"), progress: Default::default(),
        }
    }

    #[test]
    fn accelerated_arithmetic() {
        let (module, decls) = checker();
        let mut env = wire::replay(&wire::encode(&decls).unwrap(), wire::Limits::default()).unwrap();
        let reader = Reader { env: &mut env, module: &module, verdicts: [0, 0] };
        let machine = machine(&reader);
        let mut tested = 0;
        for (id, op) in machine.arithmetic.iter().enumerate() {
            let Some(op) = op else { continue };
            tested += 1;
            for (a, b) in [
                (0, 0), (0, 1), (1, 0), (2, 3), (3, 2), (7, 7),
                (15, 16), (16, 15), (255, 1), (256, 1),
            ] {
                let call = Const(id as u32, vec![]).expr().app(NatLit(a).expr()).app(NatLit(b).expr());
                let fast = match machine.run(Code(call.clone(), Rc::default())) {
                    Number(n) => NatLit(n).expr(),
                    Data(i, args) if args.is_empty() => Const(i, vec![]).expr(),
                    _ => panic!("unexpected result for {op}({a}, {b})"),
                };
                assert!(reader.env.def_eq(0, &call, &fast, FUEL).unwrap(), "{op}({a}, {b})");
            }
        }
        assert_eq!(tested, 7);
    }

    pub(super) fn with_limits(reader: &Reader<'_>, bytes: &[u8], limits: Option<wire::Limits>) -> (bool, usize) {
        let machine = machine(reader);
        let nat = Code(Nat.expr(), Rc::default()).value();
        let cons = reader.id("Cons");
        let nil = Data(reader.id("Nil"), vec![nat.clone()]).value();
        let input = bytes.iter().rev().fold(nil, |tail, &b| {
            Data(cons, vec![nat.clone(), Number(b.into()).value(), tail]).value()
        });
        let root = Code(Const(reader.id("decode_and_check"), vec![]).expr(), Rc::default()).value();
        let call = if let Some(limits) = limits {
            // Reuse the checked entry point's finish continuation. Change
            // only the two initial counters in decode(finish, Input(...)).
            let Kind::Def(body) = &reader.env.decl(reader.id("decode_and_check")).unwrap().kind
                else { unreachable!() };
            let Lam(_, body) = &**body else { unreachable!() };
            let (decode, args) = spine(body);
            assert_eq!(decode, reader.id("decode"));
            let (cursor, fields) = spine(args[1]);
            assert_eq!(cursor, reader.id("Input"));
            let defaults = wire::Limits::default();
            assert_eq!(reader.natural(fields[1]), u64::from(defaults.elements));
            assert_eq!(reader.natural(fields[2]), u64::from(defaults.offsets));
            let start = Code(Const(decode, vec![]).expr(), Rc::default()).value();
            let finish = Code(args[0].clone(), Rc::default()).value();
            let xs = Data(cursor, vec![input, Number(limits.elements.into()).value(),
                Number(limits.offsets.into()).value()]).value();
            Apply(Apply(start, finish).value(), xs)
        } else {
            Apply(root, input)
        };
        let result = machine.number(&call.value());
        assert!(result <= 1);
        (result == 1, machine.progress.get())
    }
}
