#!/usr/bin/env bash
# The corpus manifest deliberately has no k1-modules dependency. Link the
# workspace's release artifacts in a separate process, outside the timer.
set -eu
root=$1
work=$2
target=${CARGO_TARGET_DIR:-../../target}
cargo build --release --target-dir "$target" -p heather-k1-modules -p heather-k1
release=$target/release
# Cargo uses either deps/ or the per-unit build/<crate>/<hash>/out layout.
shopt -s nullglob
paths=(-L "dependency=$release/deps")
for out in "$release"/build/heather-*/[0-9a-f]*/out; do
    paths+=(-L "dependency=$out")
done
rustc --edition 2024 -O -D warnings tests/support/full_tactic_engines_cache.rs \
    "${paths[@]}" --extern "heather_k1_modules=$release/libheather_k1_modules.rlib" \
    --extern "heather_k1=$release/libheather_k1.rlib" -o "$work/bench"
"$work/bench" "$root" "$work" "$3"
