#!/usr/bin/env python3
"""Compare real property assignments, including throws and final descriptors, to Heather."""
from assignment_probes import ASSIGNMENTS, cases, observation
from shell_probes import run


if __name__ == "__main__":
    run(__doc__, ASSIGNMENTS, cases(), observation, "assignment")
