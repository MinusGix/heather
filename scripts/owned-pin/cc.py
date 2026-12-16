"""Generate the source agreement proof for cc_solve."""

import sys

sys.dont_write_bytecode = True
from generate import generate


# One-based joins in preorder, excluding the loop and access guards.
# neg records inverted branches. flags identifies a word flag produced
# by a short-circuit expression over earlier comparisons.
rules = {
    'cc_solve': dict(neg=(1,), flags={7: ('&', -5, 6)}),
    'cc_init::loop1_run': dict(neg=(1,)),
    'cc_register_sig': dict(neg=(3,)),
    'cc_saturate::run': dict(neg=(1, 2, 3)),
    'cc_merge_ctors': dict(neg=(1, 6), flags={5: ('&', -3, 4)}),
    'cc_ex_push': dict(neg=(1,)),
    'cc_run_explain::run': dict(neg=(1, 2, 3)),
    'cc_pf_lca::run': dict(flags={4: ('|', ('|', 1, 2), 3)}),
    'cc_walk_to_lca::run': dict(flags={3: ('|', 1, 2)}),
    'cc_emit_pf_edge': dict(neg=(2,)),
    'cc_proof_has_edge::run': dict(flags={3: ('&', 1, 2), 6: ('|', 3, ('&', 4, 5))}),
}


if __name__ == "__main__":
    generate("lib/native/solver/cc_native.hthr", "cc_solve", "cc_pin_", rules=rules)
