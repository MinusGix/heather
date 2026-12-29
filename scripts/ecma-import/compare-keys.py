#!/usr/bin/env python3
"""Check conversion method order, receivers, arguments and results on real proxies."""
from key_probes import KEYS, cases, observation
from shell_probes import run


if __name__ == "__main__":
    run(__doc__, KEYS, cases(), observation, "keys")
