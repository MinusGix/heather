"""Generate the source agreement proof for cc_solve."""

import sys

sys.dont_write_bytecode = True
from generate import Routine, generate


# Reflected function order. Each lifted loop names its result fields,
# counter and (for increasing loops) upper bound. The signed indices in
# flags refer to source comparisons before conversion to a word.
routines = {
    0: Routine('cc_solve', 'buf mode', neg=(1,), flags={7: ('&', -5, 6)}),
    1: Routine('cc_init', 'buf n_nodes n_eqs'),
    2: Routine('cc_init::loop1_run', 'n_nodes aux buf i', 'buf', 'i', 'n_nodes', (1,), measured=True),
    3: Routine('cc_link_use_l', 'buf p l_rep'),
    4: Routine('cc_link_use_r', 'buf p r_rep'),
    5: Routine('cc_register_sig', 'buf p', neg=(3,)),
    6: Routine('cc_find', 'buf start'),
    7: Routine('cc_find::run', 'buf cur fuel', 'cur fuel', 'fuel'),
    8: Routine('cc_sig_probe', 'buf rl rr'),
    9: Routine('cc_sig_probe::run', 'buf rl rr mask sig_base slot fuel res', 'slot fuel res', 'fuel'),
    10: Routine('cc_enqueue', 'buf a b kind arg_a arg_b'),
    11: Routine('cc_init::loop2_run', 'n_eqs eqs_base buf k', 'buf', 'k', 'n_eqs'),
    12: Routine('cc_saturate', 'buf'),
    13: Routine('cc_saturate::run', 'buf fuel', 'buf fuel', 'fuel', '', (1, 2, 3), measured=True),
    14: Routine('cc_rd', 'buf idx'),
    15: Routine('cc_pf_link', 'buf a b kd arg_a arg_b'),
    16: Routine('cc_pf_reroot', 'buf start'),
    17: Routine('cc_pf_reroot::run', 'buf cur prev pkd pa pb fuel', 'buf cur prev pkd pa pb fuel', 'fuel'),
    18: Routine('cc_wr', 'buf idx value'),
    19: Routine('cc_do_union', 'buf r_big r_small'),
    20: Routine('cc_move_uses', 'buf r_big r_small'),
    21: Routine('cc_move_uses::loop1_run', 'r_big aux buf cur_l fuel_l', 'buf cur_l fuel_l', 'fuel_l'),
    22: Routine('cc_move_uses::loop2_run', 'r_big aux buf cur_r fuel_r', 'buf cur_r fuel_r', 'fuel_r'),
    23: Routine('cc_merge_ctors', 'buf r_big r_small', neg=(1, 6), flags={5: ('&', -3, 4)}),
    24: Routine('cc_merge_ctors::run', 'c1 c2 n1 n2 rem buf', 'n1 n2 rem buf', 'rem'),
    25: Routine('cc_compress_all', 'buf n_nodes'),
    26: Routine('cc_compress_all::run', 'n_nodes buf i', 'buf', 'i', 'n_nodes'),
    27: Routine('cc_run_explain', 'buf src dst'),
    28: Routine('cc_ex_push', 'buf u v', neg=(1,)),
    29: Routine('cc_run_explain::run', 'buf fuel', 'buf fuel', 'fuel', '', (1, 2, 3), measured=True),
    30: Routine('cc_pf_lca', 'buf u0 v0'),
    31: Routine('cc_pf_depth', 'buf start'),
    32: Routine('cc_pf_depth::run', 'buf cur d fuel', 'cur d fuel', 'fuel'),
    33: Routine('cc_pf_up', 'buf start steps'),
    34: Routine('cc_pf_up::run', 'buf cur rem', 'cur rem', 'rem'),
    35: Routine('cc_pf_lca::run', 'buf u v fuel', 'u v fuel', 'fuel', flags={4: ('|', ('|', 1, 2), 3)}),
    36: Routine('cc_walk_to_lca', 'buf start lca'),
    37: Routine('cc_walk_to_lca::run', 'lca buf cur fuel', 'buf cur fuel', 'fuel', flags={3: ('|', 1, 2)}),
    38: Routine('cc_emit_pf_edge', 'buf node', neg=(2,)),
    39: Routine('cc_proof_has_edge', 'buf u v'),
    40: Routine('cc_proof_has_edge::run', 'buf u v pbase plen hit i', 'hit', 'i', 'plen', flags={3: ('&', 1, 2), 6: ('|', 3, ('&', 4, 5))}),
    41: Routine('cc_solve::run', 'n_neqs buf neqs_base hit k', 'hit', 'k', 'n_neqs'),
}


if __name__ == "__main__":
    generate("lib/native/solver/cc_native.hthr", "cc_solve", "cc_pin_", routines)
