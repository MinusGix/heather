#!/usr/bin/env python3
"""Compare final exact Number residues and the effect of adding one full period."""
import subprocess
import sys

from number_word_probes import WORDS, cases, observation, predict, statement
from shell_probes import run_common


if __name__ == "__main__":
    try:
        run_common(__doc__, WORDS, cases(), observation, "bigint-conversions", predict=predict, statement=statement)
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
