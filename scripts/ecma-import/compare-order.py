#!/usr/bin/env python3
"""Check the four relational operators, both reads and ordered conversion hooks."""
import subprocess
import sys

from order_probes import CORE, WEB, browser_cases, cases, observation
from shell_probes import run_platform


if __name__ == "__main__":
    try:
        run_platform(__doc__, CORE, WEB, cases(), browser_cases(), observation, "order", fixture="key")
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
