#![forbid(unsafe_code)]

use heather_elab_v2_arena::{Module, TacticProducer, tac_host::{Id, TacHost}};
use heather_k1::{Expr, Node, wire};
use heather_syntax_v2::parse_file;

struct Search;
impl TacticProducer for Search {
    fn name(&self) -> &str { "search" }

    fn run(&self, host: &mut TacHost<'_>, args: &[Expr]) -> Result<Expr, String> {
        let s = host.snapshot(8, 32).unwrap();
        let target = s.view(s.goal).unwrap();
        assert!(matches!(*target.term, Node::Id(..)));
        assert_eq!(target.scope, 2);
        assert_eq!(s.locals.len(), 2);
        assert_eq!(target.children[1], target.children[2]);
        assert_eq!(target.children[1], s.args[0]);
        let spine = s.spine(s.args[0]);
        assert!(matches!(*s.view(spine.head).unwrap().term,
            Node::Const(id, _) if Some(id) == host.global("f")));
        assert_eq!(spine.args.len(), 1);
        assert_eq!(*s.view(spine.args[0]).unwrap().term, Node::Var(1));
        assert_eq!(host.snapshot(8, 32).unwrap().args, s.args);
        assert_eq!(host.snapshot(8, 0).unwrap().goal, Id::Cut);
        let shallow = host.snapshot(1, 32).unwrap();
        assert_eq!(shallow.spine(shallow.args[0]).head, Id::Cut);
        assert_eq!(host.infer(args[1].clone()).unwrap(), *host.goal());

        assert!(host.assign(0, args[0].clone()));
        let mark = host.mark();
        assert!(host.assign(1, Node::Zero.expr()));
        assert!(host.assign(2, Node::Var(99).expr()));
        assert!(host.quote(host.get(1).unwrap().clone()).is_err());
        assert!(host.quote(host.get(2).unwrap().clone()).is_err());
        host.restore(mark);
        assert!(host.get(1).is_none() && host.get(2).is_none());
        assert_eq!(host.get(0), Some(&args[0]));
        assert!(host.assign(1, args[1].clone()));
        host.quote(host.get(1).unwrap().clone()).map_err(|e| format!("{e:?}"))
    }
}

#[test]
fn inspect_backtrack_and_replay() {
    let mut m = Module::default();
    m.register_producer(Search);
    let ast = parse_file("fn f(x: Nat) -> Nat { x }
        theorem demo(x: Nat, p: f(x) == f(x)): f(x) == f(x) { by search(f(x), p) }");
    assert!(ast.errors.is_empty());
    let mut batch = Vec::new();
    m.extend_with(&ast, |d| batch.push(d)).unwrap();
    let bytes = wire::encode(&m.reference_batch(0, &batch).unwrap()).unwrap();
    assert_eq!(wire::replay(&bytes, wire::Limits::default()).unwrap().len(), 2);
}

#[test]
fn rollback_cannot_refund_requests_or_bypass_final_check() {
    struct Substitute;
    impl TacticProducer for Substitute {
        fn name(&self) -> &str { "substitute" }
        fn run(&self, host: &mut TacHost<'_>, args: &[Expr]) -> Result<Expr, String> {
            host.quote(args[0].clone()).unwrap();
            for _ in 1..64 {
                let mark = host.mark();
                host.snapshot(0, 0).unwrap();
                host.restore(mark);
            }
            assert!(matches!(host.snapshot(1, 1), Err(heather_k1::Error::Fuel)));
            Ok(Node::Zero.expr())
        }
    }
    let mut m = Module::default();
    m.register_producer(Substitute);
    let ast = parse_file("theorem bad(p: 1 == 1): 1 == 1 { by substitute(p) }");
    assert!(ast.errors.is_empty());
    let error = m.extend(&ast).unwrap_err();
    assert_eq!(error.message, "K1 rejected declaration");
    assert!(!error.is_resource_error());
    assert!(m.is_empty());
}
