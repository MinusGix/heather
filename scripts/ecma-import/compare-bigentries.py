#!/usr/bin/env python3
"""Compare coercion traces, exact results and error classes at BigInt entry points."""
import subprocess
import sys

from bigentry_probes import ENTRIES, cases, observation
from shell_probes import run_common


if __name__ == "__main__":
    try:
        run_common(__doc__, ENTRIES, cases(), observation, "bigint-conversions")
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
