# Called from scripts/bench-native at the repository root. Build only the
# owned examples in this comparison. No generated linked bindings needed.
set -euo pipefail
if (( $# > 1 )) || [[ $# == 1 && $1 != --quick ]]; then
    echo 'usage: scripts/bench-native --kernels [--quick]' >&2
    exit 2
fi
if [[ $(uname -m) != x86_64 ]] || ! grep -qw popcnt /proc/cpuinfo; then
    echo 'bench-native --kernels requires Linux x86-64 with POPCNT' >&2
    exit 2
fi
cc=${CC:-cc}
work=target/bench-native/kernels
src=perf/bench/kernels
mkdir -p "$work"
ulimit -t "${HEATHER_BENCH_CPU_SECS:-1500}" -c 0
if [[ -z ${HEATHER:-} ]]; then
    cargo build -q --release -p heather-cli
    HEATHER=target/release/heather
fi
ulimit -v 8388608
export HEATHER_LIMITS=dev,cpu=${HEATHER_BENCH_CPU_SECS:-1500}

objects=()
build() {
    local module=$1 entry=$2 sym=$3
    shift 3
    local out="$work/$sym"
    echo "Compiling $sym" >&2
    "$HEATHER" compile-owned "examples/owned-native/$module.hthr" "$entry" \
        --symbol "$sym" --asm "$out.s" --cache --kernel-workers 1 "$@" > "$out.log" 2>&1 ||
        { cat "$out.log" >&2; exit 1; }
    objects+=("$out.s")
}
for mode in opt plain; do
    flags=()
    if [[ $mode == plain ]]; then flags+=(--no-optimize); fi
    for fn in distance masks scan; do
        build levenshtein "$fn" "${mode}_$fn" "${flags[@]}"
    done
    for fn in crc32 crc_table crc_update; do
        build crc "$fn" "${mode}_$fn" "${flags[@]}"
    done
done
build levenshtein_row row_distance opt_row

"$cc" -std=c11 -O3 -mpopcnt -Wall -Wextra -Werror "$src/bench.c" "$src/reference.c" "${objects[@]}" -lz -o "$work/bench"
{
    git describe --always --dirty
    "$cc" --version | sed -n '1p'
    sed -n 's/^model name[^:]*: //p' /proc/cpuinfo | sed -n '1p'
    sed -n 's/^Cpus_allowed_list:[[:space:]]*/CPU affinity /p' /proc/self/status
} >"$work/environment.txt"
echo 'Verifying and timing kernels' >&2
if ! "$work/bench" "$@" >"$work/samples.tsv" 2>>"$work/environment.txt"; then
    cat "$work/environment.txt" >&2
    exit 1
fi
python3 "$src/report.py" "$work" | tee "$work/report.txt"
echo "Report and samples in $work/" >&2
