#!/usr/bin/env python3
"""Compare BigInt formatting on both sides of radix powers."""
import subprocess
import sys

from radix_probes import RADIX, cases, observation, predict, statement
from shell_probes import run_common


if __name__ == "__main__":
    try:
        run_common(__doc__, RADIX, cases(), observation, "bigint-format", predict=predict, statement=statement)
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
