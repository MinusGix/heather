#!/usr/bin/env python3
"""Compare BigInt AND, OR and XOR on arbitrary-precision signed operands."""
import subprocess
import sys

from bitwise_probes import BITWISE, cases, observation, predict, statement
from shell_probes import run_common


if __name__ == "__main__":
    try:
        run_common(__doc__, BITWISE, cases(), observation, "bigint-operators", predict=predict, statement=statement)
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
