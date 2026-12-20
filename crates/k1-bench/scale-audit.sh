#!/usr/bin/env bash
# Link the workspace code generator without adding a Cargo dependency.
set -eu
cd "$(dirname "$0")/../.."
dir=${CARGO_TARGET_DIR:-target}/release
cargo build --release --locked -p heather-k1 -p heather-k1-codegen -p heather-k1-derive \
    -p heather-elab-v2-arena -p heather-syntax-v2
args=()
for name in heather_k1 heather_k1_codegen heather_k1_derive heather_elab_v2_arena heather_syntax_v2; do
    args+=(--extern "$name=$dir/lib$name.rlib")
done
for path in "$dir"/deps "$dir"/build/*/*/out; do
    if [[ -d $path ]]; then args+=(-L "dependency=$path"); fi
done
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${AUDIT_RUSTC:-rustc}" -D warnings --edition=2024 -O "${args[@]}" crates/k1-bench/src/scale_audit.rs -o "$tmp/run"
rustc -V
gcc --version | head -1
grep -m1 'model name' /proc/cpuinfo
cd "$tmp"
./run
