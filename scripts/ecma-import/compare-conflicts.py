#!/usr/bin/env python3
"""Compare declaration conflicts across JavaScript engines."""
import subprocess
import sys

from shell_probes import collect, platform_parser
from conflict_probes import MODULE, POLICIES, PROBE, cases, check, observe_modules


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="replay the proof bundle in both Rust kernels")
    parser.add_argument("--diff", action="store_true", help="print every disagreement")
    parser.add_argument("--modules", action="store_true", help="use actual modules instead of function bodies")
    parser.add_argument("--policy", choices=POLICIES, default="amended",
                        help="exit on differences for this policy (default: amended). All three are checked.")
    args = parser.parse_args()
    inputs = cases(args.modules)
    if args.modules:
        samples = collect(args, MODULE.prefix, inputs, lambda row: row, observe_shell=observe_modules)
    else:
        samples = collect(args, PROBE.prefix, inputs, lambda row: row)
    if check(inputs, samples, args.replay, policy=args.policy, detail=args.diff, module=args.modules):
        sys.exit("Engine disagreements above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
