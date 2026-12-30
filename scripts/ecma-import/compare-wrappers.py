#!/usr/bin/env python3
"""Compare conversion order, proxy revocation and wrapper contents."""
import subprocess
import sys

from shell_probes import run_platform
from wrapper_probes import WRAPPERS, WEB, cases, browser_cases, observation


if __name__ == "__main__":
    try:
        run_platform(__doc__, WRAPPERS, WEB, cases(), browser_cases(), observation, "wrapper-constructors")
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
