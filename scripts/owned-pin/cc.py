"""Generate the source agreement proof for cc_solve."""

import sys

sys.dont_write_bytecode = True
from generate import generate


# Join numbers are one-based in preorder, excluding loop and access
# guards. neg records inverted branches that IR alone cannot recover.
rules = {
    'cc_solve': dict(neg=(1,)),
    'cc_init::loop1_run': dict(neg=(1,)),
    'cc_register_sig': dict(neg=(3,)),
    'cc_saturate::run': dict(neg=(1, 2, 3)),
    'cc_merge_ctors': dict(neg=(1, 6)),
    'cc_ex_push': dict(neg=(1,)),
    'cc_run_explain::run': dict(neg=(1, 2, 3)),
    'cc_emit_pf_edge': dict(neg=(2,)),
}


if __name__ == "__main__":
    generate("lib/native/solver/cc_native.hthr", "cc_solve", "cc_pin_", rules=rules)
