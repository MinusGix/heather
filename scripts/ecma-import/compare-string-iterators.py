#!/usr/bin/env python3
"""Check String iterator result objects and their UTF-16 contents after completion."""
import subprocess
import sys

from string_iterator_probes import PROBE, cases, decode, predict
from shell_probes import run_common


if __name__ == "__main__":
    try:
        run_common(__doc__, PROBE, cases(), decode, "codePoints", predict=predict)
    except (OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
