#[path = "support/arena.rs"]
pub mod arena;
use arena::Module;
use heather_k1::{Decl, wire};
use heather_syntax_v2::{format_ast, parse_file};

fn check(src: &str, count: usize, proofs: usize) -> (String, Vec<u8>) {
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors.first());
    let mut m = Module::default();
    let mut decls = Vec::new();
    let start = std::time::Instant::now();
    m.extend_with(&ast, |decl| decls.push(decl))
        .unwrap_or_else(|e| {
            panic!(
                "line {} {:?}: {}",
                1 + src[..e.span.start as usize].matches('\n').count(),
                &src[e.span],
                e.message
            )
        });
    let elapsed = start.elapsed();
    let opaque = decls
        .iter()
        .filter(|d| {
            matches!(
                d,
                Decl::Def {
                    reducible: false,
                    ..
                }
            )
        })
        .count();
    eprintln!(
        "{} lines {} roots {} proofs {elapsed:?}",
        src.lines().count(),
        ast.roots.len(),
        opaque
    );
    assert_eq!((ast.roots.len(), opaque), (count, proofs));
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
    ($name:ident,$count:literal,$proofs:literal) => {
        #[test]
        fn $name() {
            let src = include_str!(concat!("../corpus/", stringify!($name), ".hthr"));
            let (fmt, bytes) = check(src, $count, $proofs);
            let (again, formatted_bytes) = check(&fmt, $count, $proofs);
            assert_eq!(again, fmt);
            assert!(
                bytes == formatted_bytes,
                "formatting changed K1 declarations"
            );
        }
    };
}
corpus!(binary, 55, 27);
corpus!(rose, 51, 26);
corpus!(control, 53, 25);
corpus!(deque, 64, 33);
