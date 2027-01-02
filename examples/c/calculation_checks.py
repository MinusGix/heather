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


def exercise(tmp):
    bad = ["over", "uninitialized", "other", "next", "branch", "sum"]
    messages = refuses(tmp / "calculation.hthr", MISSING, bad, marker="c_assign")
    for name, message in zip(bad, messages, strict=True):
        expected = "Tactic::Query::Found" if name == "branch" else "Calculation::Evaluates"
        require(message.startswith(f"there is no instance of `C::{expected}"), message)
    return len(bad)
