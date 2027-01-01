#!/usr/bin/env python3
"""Compare resource getters, callbacks, errors and captured bindings at block exit."""
import subprocess
import sys

from declaration_probes import PROBE, cases, decode, predict
from shell_probes import run_common


if __name__ == "__main__":
    try:
        run_common(__doc__, PROBE, cases(), decode, "disposal", predict=predict)
    except (OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
