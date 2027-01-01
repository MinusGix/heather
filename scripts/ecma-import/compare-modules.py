#!/usr/bin/env python3
"""Compare re-exported bindings and namespaces in five-module graphs."""
import subprocess
import sys

from module_probes import cases, decode, observe, predict, probe
from probe_results import compare
from shell_probes import collect, platform_parser


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--edition", choices=("2025", "2026"), default="2026")
    parser.add_argument("--replay", action="store_true", help="replay equations and differences in both Rust kernels")
    args = parser.parse_args()
    old = args.edition == "2025"
    inputs = cases(old)
    results = collect(args, "modules", inputs, decode, observe_shell=observe)
    print(f"Comparing module export observations with ES{args.edition}.", flush=True)
    if compare(probe(old), inputs, results, args.replay, predict=predict):
        sys.exit("Engine differences from the selected edition above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
