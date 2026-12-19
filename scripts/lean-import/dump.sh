#!/usr/bin/env bash
# usage: dump.sh <lean checkout>/x86-model/x86/lean <json dir> State/Cet State/Debug ...
# Has Lean read each module and write what it understood to <json dir>/X86.<Module>.json.
# `lake` must be on PATH (the checkout's lean-toolchain picks the Lean version), and the
# checkout must have been built once (`lake build`), so that imports resolve.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
L=$1; J=$(mkdir -p "$2" && cd "$2" && pwd); shift 2
cd "$L"
for m in "$@"; do
  lake env lean --run "$HERE/Dump.lean" "X86/$m.lean" "X86.$(echo "$m" | tr / .)" "$J/X86.$(echo "$m" | tr / .).json"
done
