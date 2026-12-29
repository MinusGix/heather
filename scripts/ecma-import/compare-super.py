#!/usr/bin/env python3
"""Check which receiver, key and prototype a super property uses."""
from shell_probes import run
from super_probes import SUPER, cases, observation, prediction


if __name__ == "__main__":
    run(__doc__, SUPER, cases(), observation, "super", predict=prediction)
