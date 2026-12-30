#!/usr/bin/env python3
"""Compare BigInt sign boundaries and both orders of signed and unsigned reads."""
import subprocess
import sys

from width_probes import WIDTH, cases, observation, predict, statement
from shell_probes import run_common


if __name__ == "__main__":
    try:
        run_common(__doc__, WIDTH, cases(), observation, "bigint-conversions", predict=predict, statement=statement)
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
