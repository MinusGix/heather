#[path = "../../k1-modules/src/files.rs"]
mod files;

#[path = "support/arena.rs"]
pub mod arena;
use arena::Module;
use heather_k1::{Decl, Env, Error, Expr, Kind, LevelExpr as L, Node::*, wire};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path};

#[test]
fn selfcheck() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("selfcheck");
    let entry = root.join("examples.hthr");
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = Module::default();
    let mut decls = Vec::new();
    let counts = [
        ("level", 35, 5),
        ("expr", 5, 0),
        ("check", 23, 0),
        ("decoder", 46, 2),
        ("examples", 31, 18),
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
    let mut env = wire::replay(&wire::encode(&decls).unwrap(), wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.env().len());
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));

    let mut reader = Reader {
        env: &mut env,
        module: &module,
    };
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
                .def_eq(0, &reader.term(args[1]), &reader.term(rhs), FUEL)
                .unwrap(),
            "{name}"
        );
    }
    reader.wire_sort();
    reader.files();
}

// Read the actual quoted inputs from the checked theorem statements.
// This keeps the native comparison independent of the prototype's rules
// without maintaining a second copy of each example.
struct Reader<'a> {
    env: &'a mut Env,
    module: &'a Module,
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

    fn level(&self, e: &Expr) -> L {
        let value = self.whnf(e);
        let (id, args) = spine(&value);
        match args.as_slice() {
            [n] if id == self.id("Lit") => L::constant(self.natural(n)),
            [p, k] if id == self.id("Atom") => L::param(self.natural(p).try_into().unwrap())
                .add(self.natural(k))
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
            [i] if id == self.id("Const") => Const(self.natural(i).try_into().unwrap(), vec![]),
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

    fn verdict(&self, name: &str, expected: Result<(), Error>) {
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
        let mut list = args[1];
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
    fn file(&mut self, label: &str, bytes: &[u8], expected: bool) {
        let native = wire::replay(bytes, wire::Limits::default()).is_ok();
        assert_eq!(native, expected, "{label}");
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

        let verdict = self.env.whnf(0, &call, 100_000_000)
            .unwrap_or_else(|e| panic!("{label}: {e:?}"));
        assert_eq!(self.natural(&verdict), u64::from(native), "{label}");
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
            univ_params: 0, params: vec![],
            members: vec![IndDecl {
                indices: vec![], sort: L::zero(),
                ctors: vec![CtorDecl { fields: vec![], result_indices: vec![] }; 2],
            }],
        });
        let quoted = |name| self.term(&Const(self.id(name), vec![]).expr());
        let sort = |i| Sort(L::constant(i)).expr();
        let unit = |i| Unit(L::constant(i)).expr();
        let triv = |i| Triv(L::constant(i)).expr();
        let package = quoted("package");
        let choice = |fields: Vec<Expr>| Decl::IndBlock(IndBlock {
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
            ("version", 3, 2),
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
