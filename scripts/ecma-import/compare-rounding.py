#!/usr/bin/env python3
"""Compare Math rounding and ToUint8Clamp immediately on each side of every byte midpoint."""
import subprocess
import sys

from rounding_probes import ROUNDING, cases, observation, predict, statement
from shell_probes import run_common


if __name__ == "__main__":
    try:
        run_common(__doc__, ROUNDING, cases(), observation, "math-rounding", predict=predict, statement=statement)
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
