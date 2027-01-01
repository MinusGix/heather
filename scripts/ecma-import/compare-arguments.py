#!/usr/bin/env python3
"""Compare mapped and ordinary arguments, including intervening descriptor changes."""
import subprocess
import sys

from arguments_cases import cases
from arguments_probes import PROBE, decode, predict
from shell_probes import run_common


if __name__ == "__main__":
    try:
        run_common(__doc__, PROBE, cases(), decode, "arguments", predict=predict)
    except (OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
