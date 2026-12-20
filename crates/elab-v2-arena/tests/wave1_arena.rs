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
            let mut n = 0;
            let result = module.extend_with(&ast, |_| n += 1);
            assert!(result.is_ok(), "{} after {n} items: {result:?}", stringify!($name));
            assert_eq!(n, $count, "checked declarations");
            assert!(module.len() >= n);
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
