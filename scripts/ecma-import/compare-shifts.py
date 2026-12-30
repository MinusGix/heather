#!/usr/bin/env python3
"""Compare the three BigInt shifts, including negative and very large counts."""
import subprocess
import sys

from shift_probes import SHIFTS, cases, observation, predict, statement
from shell_probes import run_common


if __name__ == "__main__":
    try:
        run_common(__doc__, SHIFTS, cases(), observation, "bigint-operators", predict=predict, statement=statement)
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
