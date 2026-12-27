#![forbid(unsafe_code)]
use heather_elab_v2_arena::{Module, TacticProducer};
use heather_k1::{Expr, Node, wire};
use heather_syntax_v2::{format_ast, parse_file};

fn replay(m: &mut Module, src: &str) {
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let mut batch = vec![];
    m.extend_with(&ast, |d| batch.push(d)).unwrap_or_else(|e| panic!("{e:?} at {}", &src[e.span]));
    let bytes = wire::encode(&m.reference_batch(0, &batch).unwrap()).unwrap();
    assert_eq!(wire::replay(&bytes, wire::Limits::default()).unwrap().len(), m.len());
}

struct Echo;
impl TacticProducer for Echo {
    fn name(&self) -> &str { "echo" }
    fn produce(&self, goal: &Expr, ctx: &[Expr], args: &[Expr]) -> Result<Expr, String> {
        assert!(matches!(**goal, Node::Id(..)));
        assert_eq!(ctx.len(), 2);
        assert_eq!(args, &[Node::Var(0).expr()]);
        Ok(args[0].clone())
    }
}

struct Liar;
impl TacticProducer for Liar {
    fn name(&self) -> &str { "liar" }
    fn produce(&self, _: &Expr, _: &[Expr], _: &[Expr]) -> Result<Expr, String> {
        Ok(Node::Zero.expr())
    }
}

#[test]
fn checked_producers_and_shadowing() {
    let mut m = Module::default();
    m.register_producer(Echo);
    replay(&mut m, "
        theorem inline(x: Nat, p: x == x): x == x { echo(p) }
        theorem explicit(x: Nat, p: x == x): x == x { by echo(p) }
        fn local(echo: Nat -> Nat) -> Nat { echo(1) }
        fn slot -> Nat { let echo := λ (x: Nat) => x; echo(2) }
        fn echo(x: Nat) -> Nat { x }
        fn global_call -> Nat { echo(3) }
        theorem global: echo(3) == 3 { Refl() }
    ");
    let err = m.extend(&parse_file("theorem shadow: Nat { by echo(1) }")).unwrap_err();
    assert!(err.message.contains("shadowed"));
}

#[test]
fn rejection_rewinds_the_arena_and_publishes_nothing() {
    let mut m = Module::default();
    m.register_producer(Liar);
    m.extend(&parse_file("fn first -> Nat { 1 }")).unwrap();
    let before = (m.len(), m.arena().nodes().len());
    for call in ["liar()", "by liar", "liar", "{ let h: 1 == 2 := liar(); h }"] {
        let src = format!("theorem bad: 1 == 2 {{ {call} }}");
        let ast = parse_file(&src);
        let err = m.extend_with(&ast, |_| panic!("published")).unwrap_err();
        assert_eq!(err.message, "K1 rejected declaration");
        assert_eq!((m.len(), m.arena().nodes().len()), before);
        assert_eq!(m.lookup("bad"), None);
    }
    m.extend(&parse_file("theorem bad: first == 1 { Refl() }")).unwrap();
}

#[test]
fn malformed_universe_is_an_error() {
    struct BadLevel;
    impl TacticProducer for BadLevel {
        fn name(&self) -> &str { "bad_level" }
        fn produce(&self, _: &Expr, _: &[Expr], _: &[Expr]) -> Result<Expr, String> {
            Ok(Node::Sort(heather_k1::LevelExpr::param(u16::MAX)).expr())
        }
    }
    let mut m = Module::default();
    m.register_producer(BadLevel);
    let err = m.extend(&parse_file("fn bad -> Sort { bad_level() }")).unwrap_err();
    assert_eq!(err.message, "unknown proof universe");
    assert!(m.is_empty());
}

const OPTION: &str = "
    inductive Option<A> { None, Some(x: A) }
    fn pure(x: Nat) -> Option<Nat> { Some(x) }
    fn bind<A, B>(o: Option<A>, k: A -> Option<B>) -> Option<B> {
        match o { None => None, Some(x) => k(x) }
    }
";

#[test]
fn option_chains_matches_and_branch_scope() {
    let src = format!("{OPTION}{}", "
        theorem arithmetic(n: Nat): n < n + 1 {{ omega() }}
        fn sum(a,b: Option<Nat>) -> Option<Nat> {
            let x <- a; let y <- b; pure(x + y)
        }
        fn pick(o: Option<Option<Nat>>, __m: Nat) -> Option<Nat> {
            match <- o { Some(x) => pure(x), _ => pure(__m) }
        }
        fn fallback(o: Option<Nat>, x: Nat) -> Nat {
            if let Some(x) = o { x } else { x }
        }
        theorem picked: pick(Some(None), 4) == pure(4) { Refl() }
        theorem yes: fallback(Some(3), 4) == 3 { Refl() }
        theorem no: fallback(None, 4) == 4 { Refl() }
        theorem skipped: sum(None, pure(2)) == None<Nat> { Refl() }
        theorem added: sum(pure(1), pure(2)) == pure(3) { Refl() }
    ");
    replay(&mut Module::default(), &src);
    replay(&mut Module::default(), &format_ast(&parse_file(&src)));
}

#[test]
fn local_and_dictionary_bind() {
    replay(&mut Module::default(), "
        fn local(bind: Nat -> (Nat -> Nat) -> Nat) -> Nat { let x <- 1; x }
        class Bind(A: Sort) { seq: A -> (A -> A) -> A }
        inst fn natBind -> Bind(Nat) { Bind::mk(λ (x: Nat, k: Nat -> Nat) => k(x)) }
        fn test -> Nat { let x <- 2; x }
        theorem ok: test == 2 { Refl() }
    ");
}

#[test]
fn bad_bindings() {
    let mut m = Module::default();
    let e = m.extend(&parse_file("fn bad -> Nat { let x <- 1; x }")).unwrap_err();
    assert!(e.message.starts_with("`<-` needs `Nat::bind`, and there is none."), "{e:?}");
    m.extend(&parse_file(OPTION)).unwrap();
    for body in ["let x <- 1; pure(x)", "if let Some(y) = pure(1) { pure(y) } else { pure(y) }"] {
        let src = format!("fn bad -> Option<Nat> {{ {body} }}");
        let err = m.extend(&parse_file(&src)).unwrap_err();
        assert_ne!(err.message, "parse error");
        assert_eq!(m.lookup("bad"), None);
    }
}
