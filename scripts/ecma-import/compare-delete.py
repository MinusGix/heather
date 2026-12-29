#!/usr/bin/env python3
"""Compare computed deletion, conversion effects and final descriptors."""
from assignment_probes import observation
from delete_probes import DELETIONS, cases, prediction
from shell_probes import run


if __name__ == "__main__":
    run(__doc__, DELETIONS, cases(), observation, "delete", predict=prediction, fixture="assignment")
