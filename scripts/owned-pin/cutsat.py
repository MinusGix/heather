"""Generate the source agreement proof for cutsat_solve."""

import sys

sys.dont_write_bytecode = True
from generate import Builder, Var, conj, generate


# Join numbers are one-based, in preorder, excluding access and loop
# guards. Record inverted conditions and comparisons tested via word flags.
rules = {
    'cutsat_solve::run': dict(neg=(1, 2, 3, 4)),
    'cs_norm_pass::run': dict(neg=(1,)),
    'cs_norm_one_row': dict(flags={8: ('|', 6, 7)}),
    'cs_find_ne_clash::run': dict(flags={4: ('&', 2, 3)}),
    'cs_vars_rel': dict(neg=(1, 2)),
    'cs_row_gcd::run': dict(neg=(2,)),
    'cs_mod::loop2_run': dict(neg=(2,)),
    'cs_norm_zero_row': dict(neg=(17, 18), flags={6: ('|', ('&', 2, 3), 4), 11: ('|', ('|', 8, 9), 10), 16: ('|', 14, 15)}),
    'cs_norm_div_row': dict(neg=(5, 6), flags={4: ('|', 2, 3)}),
    'cs_div::loop2_run': dict(neg=(2,)),
    'cs_sm_ceil_neg': dict(flags={7: ('|', 5, 6)}),
    'cs_dvd_cut_step::run': dict(neg=(2,)),
    'cs_dvd_cut_step::run::run': dict(neg=(1,)),
    'cs_try_dvd_pair': dict(neg=(1, 15, 16), flags={7: ('&', 5, 6), 11: ('|', 9, 10), 14: ('|', 12, 13)}),
    'cs_sm_add_neg': dict(flags={3: ('|', 1, 2)}),
    'cs_sm_add_mag': dict(flags={3: ('|', 1, 2)}),
    'cs_sm_scale_neg': dict(flags={13: ('&', 11, 12)}),
    'cs_var_in_dvd_ne::run': dict(flags={3: ('|', 1, 2), 5: ('&', 3, -4)}),
    'cs_eq_step::loop2_run': dict(neg=(1,)),
    'cs_subst_one_row': dict(flags={4: ('|', ('|', 1, 2), 3), 11: ('|', 9, 10)}),
    'cs_subst_one_row::loop1_run': dict(flags={5: ('|', 2, 4)}),
    'cs_try_antisym::run': dict(neg=(2,)),
    'cs_try_antisym_row::run': dict(flags={5: ('&', ('&', -2, 3), 4)}),
    'cs_fm_step': dict(neg=(1,)),
    'cs_pick_fm_var::run::run': dict(neg=(2,)),
    'cs_fm_step::loop1_run': dict(flags={4: ('&', -2, 3)}),
    'cs_fm_for_pos::run': dict(flags={3: ('&', 1, -2)}),
    'cs_fm_combine': dict(neg=(1,)),
    'cs_fm_combine::loop1_run': dict(flags={7: ('|', ('|', 2, 4), 6)}),
    'cs_fm_step::loop2_run': dict(flags={3: ('&', 1, -2)}),
}

# Most tests are ordinary conditionals. These lifted loops retain a
# branch equation for the recursor's decrease proof.
equations = {
    'cs_find_unit_var::run': {4},
    'cs_eq_step::loop2_run': {1},
}


class CutBuilder(Builder):
    def code(self, i, special=None):
        self.arms = {}
        return super().code(i, special)

    def call_evidence(self):
        # In the largest routine, check each equality at its expected
        # type. Converting the entire inferred conjunction exhausts fuel.
        if self.f.name == 'cs_fm_combine':
            return conj(self.needs)
        return super().call_evidence()

    def route(self, ty, tests):
        def atom(i):
            ref = self.references[abs(i)]
            return f'atom_test<{ty}>({ref})' + ('.neg()' if i < 0 else '')

        first, *rest = tests
        return atom(first) + ''.join(f'.both({atom(i)})' for i in rest)

    def merge(self, k, c, y, n, reverse):
        if len(y) != 2:
            return super().merge(k, c, y, n, reverse)
        # A statement assigns two variables together. Its join selects
        # the packed pair and only then projects the two values.
        buffered = y[1].buf
        if y[0].buf or n[0].buf or n[1].buf != buffered:
            raise ValueError(f"unexpected pair in {self.f.name} at join {k}")
        tests = [-k if reverse else k]
        if self.f.name == 'cs_pick_fm_var::run':
            # Both short-circuit failures keep the old best variable
            # and cost. Defer the outer merge until both tests are known.
            if k == 2:
                return y
            tests = [1, 2]
        ty = 'Mutated<u64,List<u64>>' if buffered else 'Mutated<u64,u64>'
        helper = 'short_update' if buffered else 'short_pair'
        args = ','.join(v.n for v in y + n)
        pair = self.let(f'{helper}({self.route(ty, tests)},{args})', 'pair')
        return [Var(pair.n + '.after'), Var(pair.n + '.value', buffered)]

    def branch(self, c, y, n, neg):
        k = next(i for i, ref in self.references.items() if ref == c.n)
        if k in equations.get(self.f.name, ()):
            return self.let(f'dependent_at(next,{self.f.encode},{self.f.valid},{c.n},{y.n},{n.n},negated:={neg})', 'edge')
        # These short-circuit tests lower directly to nested returns,
        # without an intermediate word flag. Recover the two destinations.
        if self.f.name == 'cs_step_room' and k == 1:
            tests = [1, -2, -3, -4, -5]
        elif self.f.name == 'cs_sm_add_mag' and k in (5, 8, 11, 14):
            tests = [k, k + 1]
        else:
            result = super().branch(c, y, n, neg)
            self.arms[result.n] = (y, n)
            return result
        for index in tests[1:]:
            y = self.arms[y.n][int(index < 0)]
        route = self.route('BudgetData()', tests)
        return self.let(f'short_result(word_return,{route},{y.n},{n.n})', 'branch')


if __name__ == "__main__":
    generate("lib/native/solver/cutsat_native.hthr", "cutsat_solve", "cs_pin_",
             rules=rules, extra_imports=("owned_pin_join",), builder_type=CutBuilder)
