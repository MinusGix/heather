#!/usr/bin/env python3
"""Check generator method results and caught exceptions across a yielding finally block."""
import subprocess
import sys

from generator_probes import PROBE, cases, decode, predict
from shell_probes import run_common


if __name__ == "__main__":
    try:
        run_common(__doc__, PROBE, cases(), decode, "generators", predict=predict)
    except (OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
