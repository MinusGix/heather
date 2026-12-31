"""Regression checks for the C proof tactics, with no compiler required."""

import re
import tempfile
from pathlib import Path

from field_checks import refuses
from k1 import ROOT, check

NEGATIVE = """import examples::c::tactic::effects;
import x86::Thread::Ranges;
import x86::Thread::Pieces;

namespace C::Tactic::Refuse {
    theorem crossing(p: Linear): Range::mk(p + bv(8, 64), 8).Apart(Range::mk(p + bv(15, 64), 4)) { by c_apart }

    theorem wrap(p: Linear): Range::mk(p - bv(7, 64), 8).Apart(Range::mk(p, 1)) { by c_apart }

    theorem names(p, q: Linear): Range::mk(p, 8).Apart(Range::mk(q, 8)) { by c_apart }

    theorem clobber(m: Bytewise, p: Linear, x: u64, y: u8):
        m.write(8, p, x).write(1, p + bv(7, 64), y).word(64, 8, p) = x
    {
        by c_load
    }

    theorem later(m: Bytewise, p: Linear, x, y: u64): m.write(8, p, x).write(8, p, y).word(64, 8, p) = x { by c_load }

    theorem short(m: Bytewise, p: Linear, x: u64): m.write(4, p, x).word(64, 4, p) = x { by c_load }

    theorem tail(m: Bytewise, p, q: Linear, x: u64): m.write(8, p, x).write(8, q, p).word(64, 8, p) = x { by c_load }

    theorem corrupt(m: Bytewise, p: Linear, x: u64): m.write(8, p, x).Agree(m, Range::mk(p + bv(7, 64), 8)) {
        by c_frame
    }

    theorem indirect(p, q: Linear):
        Object::Effect::Away(Range::mk(p, 8), [Object::Effect::Put::mk(q, 8, p)])
    {
        by c_away
    }

    theorem batch(p: Linear):
        Object::Effect::Away(Range::mk(p, 8), [Object::Effect::Put::mk(p + bv(6, 64), 8, p)])
    {
        by c_away
    }
}
"""


def exercise(tmp):
    source = tmp / "tactics.hthr"
    source.write_text("import examples::c::tactic::tests;\nimport examples::c::tactic::batches;\n")
    check(source, wire=source.with_suffix(".k1"), seconds=600, arena_fuel=3_000_000_000)
    names = re.findall(r"theorem (\w+)\(", NEGATIVE)
    refuses(tmp / "tactic_failures.hthr", NEGATIVE, names, "cannot separate byte ranges",
            "there is no instance", "need a full-width write", "a store may modify",
            "a write may overlap", marker="c_apart")
    print(f"Rejected {len(names)} false or unsupported memory proofs", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as temp:
        exercise(Path(temp))
