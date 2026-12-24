#![forbid(unsafe_code)]
use heather_elab_v2_arena::Module;
use heather_syntax_v2::parse_file;

#[test]
fn nat_abel_needs_no_imports() {
    let mut module = Module::default();
    module
        .extend(&parse_file(
            "theorem commute(x, y: Nat): x + (y + 0) == y + x { by abel }",
        ))
        .unwrap();
    // Multiplication is opaque to the additive normalizer.
    module
        .extend(&parse_file(
            "theorem product(x, y: Nat): x * y == y * x { by abel }",
        ))
        .unwrap_err();
}
