#!/usr/bin/env python3
"""Check generator parameter effects, the inherited prototype and retained results."""
import subprocess
import sys

from generator_entry_probes import PROBE, cases, decode, predict
from shell_probes import run_common


if __name__ == "__main__":
    try:
        run_common(__doc__, PROBE, cases(), decode, "generatorEntry", predict=predict)
    except (OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
