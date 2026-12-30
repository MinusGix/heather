#!/usr/bin/env python3
"""Compare Number predicates and collisions after converting adjacent BigInts."""
import subprocess
import sys

from integer_probes import INTEGERS, cases, observation, predict
from shell_probes import run_common


if __name__ == "__main__":
    try:
        run_common(__doc__, INTEGERS, cases(), observation, "number-predicates", predict=predict)
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
