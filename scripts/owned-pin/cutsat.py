"""Generate the source agreement proof for cutsat_solve."""

import sys

sys.dont_write_bytecode = True
from generate import Builder, conj, generate


# Most tests are ordinary conditionals. These lifted loops retain a
# branch equation for the recursor's decrease proof.
equations = {
    'cs_find_unit_var::run': {4},
    'cs_eq_step::loop2_run': {1},
}


class CutBuilder(Builder):
    def call_evidence(self):
        # In the largest routine, check each equality at its expected
        # type. Converting the entire inferred conjunction exhausts fuel.
        if self.f.name == 'cs_fm_combine':
            return conj(self.needs)
        return super().call_evidence()

    def branch(self, k, c, y, n, neg):
        if k in equations.get(self.f.name, ()):
            self.uses_join = True
            return self.let(f'dependent_at(next,{self.f.encode},{self.f.valid},{c.n},{y.n},{n.n},negated:={neg})', 'edge')
        return super().branch(k, c, y, n, neg)


if __name__ == "__main__":
    generate("lib/native/solver/cutsat_native.hthr", "cutsat_solve", "cs_pin_",
             builder_type=CutBuilder)
