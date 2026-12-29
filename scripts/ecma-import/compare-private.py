#!/usr/bin/env python3
"""Check private names and class initialization on script shells and optional offline browsers."""
import subprocess
import sys

from private_probes import PLATFORM, PRIVATE, browser_cases, cases, observation, prediction
from shell_probes import run_platform


if __name__ == "__main__":
    try:
        run_platform(__doc__, PRIVATE, PLATFORM, cases(), browser_cases(), observation, "private", prediction)
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
