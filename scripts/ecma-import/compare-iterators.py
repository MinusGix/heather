#!/usr/bin/env python3
"""Compare receiver, getter, body and close order in one- and two-step for-of loops."""
import subprocess
import sys

from iterator_probes import PROBE, cases, decode, predict
from shell_probes import run_common


if __name__ == "__main__":
    try:
        run_common(__doc__, PROBE, cases(), decode, "iterators", predict=predict)
    except (OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
