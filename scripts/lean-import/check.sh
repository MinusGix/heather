#!/usr/bin/env bash
# usage: check.sh <out lib dir> state/cet state/debug ...   (kernel-checks each printed module)
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
O=$1; shift
for m in "$@"; do
  r=$("$ROOT/target/release/heather" check --limits dev --cache -L "$ROOT/lib" -L "$O" "$O/x86/$m.hthr" 2>&1 | grep -v "^note" )
  if echo "$r" | grep -q "^error"; then echo "== $m"; echo "$r" | grep -A7 "^error" | head -${LINES_MAX:-24}; else echo "== $m: $(echo "$r" | tail -1 | sed 's/.*: //')"; fi
done
