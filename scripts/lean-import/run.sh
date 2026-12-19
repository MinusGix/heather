#!/usr/bin/env bash
# usage: run.sh <lean checkout>/x86-model/x86/lean <json dir> <out lib dir> State/Cet State/Debug ...
# Prints each module from its dump (made by dump.sh) into <out lib dir>/x86/<path>.hthr.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
L=$1; J=$2; O=$3; shift 3
for m in "$@"; do
  rel=$(python3 -c "
import re,sys
print('/'.join(re.sub(r'(?<=[a-z0-9])(?=[A-Z])','_',p).lower() for p in sys.argv[1].split('/')))" "$m")
  python3 "$HERE/translate.py" "$J/X86.$(echo "$m" | tr / .).json" "$L/X86/$m.lean" -o "$O/x86/$rel.hthr"
done
