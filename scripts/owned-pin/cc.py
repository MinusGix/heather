"""Generate the source agreement proof for cc_solve."""

import sys

sys.dont_write_bytecode = True
from generate import generate


if __name__ == "__main__":
    generate("lib/native/solver/cc_native.hthr", "cc_solve", "cc_pin_")
