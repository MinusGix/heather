#![forbid(unsafe_code)]
use heather_elab_v2_arena::Module;
use heather_syntax_v2::parse_file;

macro_rules! wave {
    ($( $name:ident => $count:literal ),*) => {$(
        #[test]
        fn $name() {
            let src = include_str!(concat!("../../k1-corpus/wave1/", stringify!($name), ".hthr"));
            let ast = parse_file(src);
            assert!(ast.errors.is_empty(), "{:?}", ast.errors);
            let mut module = Module::default();
            let mut batch = vec![];
            let result = module.extend_with(&ast, |decl| batch.push(decl));
            let n = batch.len();
            assert!(result.is_ok(), "{} after {n} items: {result:?}", stringify!($name));
            assert_eq!(n, $count, "checked declarations");
            assert!(module.len() >= n);
            let decls = module.reference_batch(0, &batch).unwrap();
            let bytes = heather_k1::wire::encode(&decls).unwrap();
            let env = heather_k1::wire::replay(&bytes, Default::default()).unwrap();
            assert_eq!(env.len(), module.len());
        }
    )*};
}

wave!(
    pair => 3,
    erased => 2,
    location => 9,
    option_result => 5,
    relation_function => 3,
    certified_lookup => 12,
    logic => 65
);
