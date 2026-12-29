#!/usr/bin/env python3
"""Check resolution, reads, writes and deletion in two nested with environments."""
from scope_probes import SCOPES, cases, observation, prediction
from shell_probes import run


if __name__ == "__main__":
    run(__doc__, SCOPES, cases(), observation, "with", predict=prediction)
