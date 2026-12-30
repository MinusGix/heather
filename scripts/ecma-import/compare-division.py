#!/usr/bin/env python3
"""Compare BigInt division and remainder, including negative operands and zero divisors."""
import subprocess
import sys

from division_probes import DIVISION, cases, observation, predict, statement
from shell_probes import run_common


if __name__ == "__main__":
    try:
        run_common(__doc__, DIVISION, cases(), observation, "bigint-operators", predict=predict, statement=statement)
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
