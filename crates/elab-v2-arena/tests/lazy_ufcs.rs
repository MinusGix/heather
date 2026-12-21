#![forbid(unsafe_code)]

// Link the lazy driver in this test only, without a cyclic crate dependency.
extern crate self as heather_k1_store;
#[path = "../../k1-store/src/lib.rs"]
mod store;
pub use store::*;
#[allow(dead_code, unused_imports)]
#[path = "../../k1-modules/src/lib.rs"]
mod modules;

#[test]
fn lazy_methods() {
    let dir = std::env::temp_dir().join(format!("k1-ufcs-{}", std::process::id()));
    let sources = [
        (
            "base",
            "struct Key { n: Nat } fn Key::read(k: Key) -> Nat { k.n } fn unused -> Nat { 9 }",
        ),
        (
            "client",
            "import base; fn get(k: Key) -> Nat { k.read() }
            theorem read_key(n: Nat): get(Key::mk(n)) == n = by decide;
            fn rebuild(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => Succ(k) } }
            theorem rebuild_id(n: Nat): rebuild(n) == n {
                match n { Zero => Refl(), Succ(k) => Refl() }
            }
            theorem under_succ(n: Nat): Succ(rebuild(n)) == Succ(n) = by grind;",
        ),
    ];
    // A cache miss on the dependency can hand its entire arena to the client.
    modules::build(&dir, &sources[..1]).unwrap();
    let cold = modules::build(&dir, &sources).unwrap();
    assert!(cold.modules["client"].hydrated < cold.modules["base"].declarations().len());
    let warm = modules::build(&dir, &sources).unwrap();
    assert!(warm.checked.is_empty());
    warm.verify_project_arena(10_000_000).unwrap();
    warm.verify_project_k1(10_000_000).unwrap();
    std::fs::remove_dir_all(dir).unwrap();
}
