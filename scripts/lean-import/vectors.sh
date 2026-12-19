#!/usr/bin/env bash
# usage: vectors.sh <lean checkout>/x86-model/x86/lean <generator>.lean <out>.hthr [generator arguments]
# Runs a vector generator of lib/x86/evidence/lean against the built upstream
# model (`lake build X86` first) and writes the Heather module of theorems it
# prints, with each `⟦c:Lean.name⟧` and `⟦d:Lean.name⟧` replaced by the copy's
# spelling, formatted by scripts/fmt. The output file is replaced only if the
# generator and the name pass succeed.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
L=$1; G=$(realpath "$2"); O=$(realpath -m "$3"); shift 3
tmp=$(mktemp)
trap 'rm -f "$tmp" "$tmp.named"' EXIT
if ! (cd "$L" && lake env lean --run "$G" "$@") > "$tmp"; then
  echo "vectors.sh: $G failed; Lean said:" >&2
  head -40 "$tmp" >&2
  exit 1
fi
python3 "$HERE/vectors.py" < "$tmp" > "$tmp.named"
mv "$tmp.named" "$O"
"$HERE/../fmt" "$O" > /dev/null
echo "$O: $(grep -c '^theorem ' "$O") theorems"
