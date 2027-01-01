#!/usr/bin/env python3
"""Compare five public own-property queries on the same proxy."""
import subprocess
import sys

from ownership_cases import cases
from ownership_probes import PROBE, decode, predict
from shell_probes import run_common


if __name__ == "__main__":
    try:
        run_common(__doc__, PROBE, cases(), decode, "ownership", predict=predict)
    except (OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
