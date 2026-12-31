#!/usr/bin/env python3
"""Check IdentifierStart, IdentifierPart, ID_Start and ID_Continue over U+0000..U+10FFFF."""
from pathlib import Path
import subprocess
import sys

from shell_probes import platform_parser
from sweep_observations import inputs
from sweep_probes import check
from unicode_id import point


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--write", type=Path, help="save the engine observations for offline comparison")
    parser.add_argument("--read", type=Path, help="use saved observations instead of running any engines")
    parser.add_argument("--point", action="append", type=point, default=[], metavar="U+HHHH",
                        help="show observations at a point, may be repeated")
    parser.add_argument("--diff", action="store_true", help="print every range of disagreement")
    parser.add_argument("--replay", action="store_true", help="also replay the proof with both Rust kernels")
    args = parser.parse_args()
    if check(inputs(args), args.replay, detail=args.diff, points=args.point):
        sys.exit("Engine disagreements above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
