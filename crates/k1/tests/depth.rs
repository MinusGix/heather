extern crate heather_k1 as k1;
mod common;
use k1::{
    Error,
    wire::{Limits, replay},
};

#[test]
fn binary_and_computed_successors() {
    for digits in 6..=8 {
        replay(&common::binary(digits), Limits::default()).unwrap();
    }
    replay(&common::fold(255, false), Limits::default()).unwrap();
    replay(&common::fold(255, true), Limits::default()).unwrap();
    replay(&common::fold(10_000, true), Limits::default()).unwrap();
    assert_eq!(
        replay(&common::fold(300_000, true), Limits::default()).err(),
        Some(Error::Depth)
    );
}
