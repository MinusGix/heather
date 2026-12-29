#!/usr/bin/env python3
"""Check loose and strict comparisons including conversion hooks and document.all."""
import subprocess
import sys

from equality_probes import CORE, WEB, browser_cases, cases, observation
from shell_probes import run_platform


if __name__ == "__main__":
    try:
        run_platform(__doc__, CORE, WEB, cases(), browser_cases(), observation, "equality", fixture="key")
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
