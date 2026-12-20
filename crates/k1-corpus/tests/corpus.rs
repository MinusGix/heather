#[path = "support/arena.rs"]
pub mod arena;
use arena::Module;
use heather_k1::{Decl, wire};
use heather_syntax_v2::{format_ast, parse_file};

fn check(src: &str, count: usize) -> (String, Vec<u8>) {
    let ast = parse_file(src);
    let mut m = Module::default();
    let mut decls = Vec::new();
    m.extend_with(&ast, |decl| decls.push(decl))
        .unwrap_or_else(|e| {
            panic!(
                "line {} {:?}: {}",
                1 + src[..e.span.start as usize].matches('\n').count(),
                &src[e.span],
                e.message
            )
        });
    assert_eq!(ast.roots.len(), count);
    let env = m.env();
    assert_eq!(decls.len(), count);
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    let replay = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), replay.len());
    for i in 0..env.len() as u32 {
        let original = env.decl(i).unwrap();
        let restored = replay.decl(i).unwrap();
        assert_eq!(original.ty, restored.ty, "signature {i}");
        assert_eq!(original.univ_params, restored.univ_params);
        assert_eq!(
            std::mem::discriminant(&original.kind),
            std::mem::discriminant(&restored.kind)
        );
    }
    (format_ast(&ast), bytes)
}

macro_rules! corpus {
    ($name:ident,$count:literal) => {
        #[test]
        fn $name() {
            let src = include_str!(concat!("../corpus/", stringify!($name), ".hthr"));
            let (fmt, bytes) = check(src, $count);
            let (again, formatted_bytes) = check(&fmt, $count);
            assert_eq!(again, fmt);
            assert!(
                bytes == formatted_bytes,
                "formatting changed K1 declarations"
            );
        }
    };
}
corpus!(nat_arith, 25);
corpus!(list_option, 24);
corpus!(vec_indexed, 20);
corpus!(c0_mini, 16);
corpus!(codata_itree, 16);
corpus!(instances, 31);
corpus!(registers, 27);
corpus!(ripple, 30);
corpus!(isort, 31);

#[test]
fn rejects_out_of_bounds() {
    let mut module = Module::default();
    module.extend(&parse_file(include_str!("../corpus/vec_indexed.hthr"))).unwrap();
    let bad = parse_file("fn past_end -> Nat { nth(two, Next(2, Next(1, First(0)))) }");
    assert!(bad.errors.is_empty());
    let err = module.extend(&bad).unwrap_err();
    assert!(err.message.contains("mismatch"), "{err:?}");
    assert!(module.lookup("past_end").is_none());
}

#[test]
fn rejects_missing_reachable_arm() {
    let mut module = Module::default();
    module.extend(&parse_file(include_str!("../corpus/vec_indexed.hthr"))).unwrap();
    for index in ["n", "0"] {
        let source = format!(
            "fn partial(n: Nat, xs: Vec(Nat, {index})) -> Nat {{ match xs {{ Cons(_, x, _) => x }} }}"
        );
        let bad = parse_file(&source);
        assert!(bad.errors.is_empty());
        let err = module.extend(&bad).unwrap_err();
        assert_eq!(err.message, "missing arm");
        assert!(module.lookup("partial").is_none());
    }
}
