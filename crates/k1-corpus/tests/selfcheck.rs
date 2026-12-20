#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_elab_v2::Module;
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
        ("level", 20, 5),
        ("expr", 5, 0),
        ("check", 17, 0),
        ("decoder", 7, 2),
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
    let env = wire::replay(&wire::encode(&decls).unwrap(), wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.env().len());
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));

    let reader = Reader {
        env: &env,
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
}

// Read the actual quoted inputs from the checked theorem statements.
// This keeps the native comparison independent of the prototype's rules
// without maintaining a second copy of each example.
struct Reader<'a> {
    env: &'a Env,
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
        assert_eq!(fun, self.id("decode_expr"));
        let mut list = args[0];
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
        assert_eq!(tag, self.id("Read"));
        let ty = self.term(fields[1]);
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
