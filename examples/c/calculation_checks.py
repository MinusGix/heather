"""A symbolic calculation must match the operands, instruction and destination."""

from field_checks import refuses
from k1 import require


MISSING = """import examples::c::tactic::calculate_tests;
import std::core::result;

namespace C::Calculation::Tests {
    theorem over(x, y: u64): expression(64).eval((x, ()), (Some(y), ())) = Ok(x - y) {
        c_calculate((x, ()), (Some(y), ()), expression(64))
    }

    theorem uninitialized(x: u64): expression(0).eval((x, ()), (None, ())) = Ok(x) {
        c_calculate((x, ()), (None, ()), expression(0))
    }

    theorem other(xs, ys: List<u32>, n, i, t: u64, x: u32, inst a: Tactic::Query::Found(xs.get(i.to_nat()), x)):
        Imported::dot.Step((xs, ys, n, ()), State::running(3, (Some(t), Some(i), ())),
            State::running(4, (Some(t + x.resize(64) * x.resize(64)), Some(i), ())))
    {
        c_assign(Imported::dot, (xs, ys, n, ()), (Some(t), Some(i), ()), 3)
    }

    theorem next(xs: List<u32>, n, i, t: u64, x: u32, inst a: Tactic::Query::Found(xs.get(i.to_nat() + 1), x)):
        Imported::dot.Step((xs, xs, n, ()), State::running(3, (Some(t), Some(i), ())),
            State::running(4, (Some(t + x.resize(64) * x.resize(64)), Some(i), ())))
    {
        c_assign(Imported::dot, (xs, xs, n, ()), (Some(t), Some(i), ()), 3)
    }

    theorem branch(xs: List<u32>, n, i, t: u64):
        Imported::dot.Step((xs, xs, n, ()), State::running(2, (Some(t), Some(i), ())),
            State::running(3, (Some(t), Some(i), ())))
    {
        c_assign(Imported::dot, (xs, xs, n, ()), (Some(t), Some(i), ()), 2)
    }

    theorem sum(xs: List<u32>, n, i, t: u64, x: u32, inst a: Tactic::Query::Found(xs.get(i.to_nat()), x)):
        Imported::dot.Step((xs, xs, n, ()), State::running(3, (Some(t), Some(i), ())),
            State::running(4, (Some(t + x.resize(64) + x.resize(64)), Some(i), ())))
    {
        c_assign(Imported::dot, (xs, xs, n, ()), (Some(t), Some(i), ()), 3)
    }
}
"""


GUARDS = """import examples::c::tactic::condition_tests;
import std::core::result;

namespace C::Calculation::Guards {
    theorem eager: Test::either(Test::neg(always), read).eval(([], ()), ()) = Ok(true) {
        c_condition(([], ()), (), Test::either(Test::neg(always), read))
    }

    theorem reversed: Test::both(read, Test::neg(always)).eval(([], ()), ()) = Ok(false) {
        c_condition(([], ()), (), Test::both(read, Test::neg(always)))
    }

    theorem unbounded(c: u8): Imported::find_byte.Step(([], 1, c, ()), State::running(1, (Some(0), ())),
        State::running(3, (Some(0), ()))) {
        by c_branch(Imported::find_byte, ([], 1, c, ()), (Some(0), ()), 1, bit := false)
    }

    theorem unreadable(c: u8): Imported::find_byte.Step(([], 0, c, ()), State::running(3, (None, ())),
        State::stopped(Ok(0))) {
        by c_ret(Imported::find_byte, ([], 0, c, ()), (None, ()), 3)
    }
}
"""


def exercise(tmp):
    bad = ["over", "uninitialized", "other", "next", "branch", "sum"]
    messages = refuses(tmp / "calculation.hthr", MISSING, bad, marker="c_assign")
    for name, message in zip(bad, messages, strict=True):
        expected = "Tactic::Query::Found" if name == "branch" else "Calculation::Evaluates"
        require(message.startswith(f"there is no instance of `C::{expected}"), message)
    guards = ["eager", "reversed", "unbounded", "unreadable"]
    messages = refuses(tmp / "conditions.hthr", GUARDS, guards, marker="c_condition")
    for name, message in zip(guards, messages, strict=True):
        expected = "Evaluates" if name == "unreadable" else "Condition"
        require(message.startswith(f"there is no instance of `C::Calculation::{expected}"), message)
    return len(bad) + len(guards)
