"""Propose one packed write, then prove RET from the state at that boundary."""

IMPORTS = """import examples::c::tactic::wide;
import examples::c::writes::report_ret;
import x86::Thread::Act::{ Need };
import x86::Syntax::LaneSize;
import x86::Syntax::Simd;
import x86::Syntax::VecShape;
import x86::Thread::Tree;
import x86::Thread::Vecs::{ Xmm };
"""


def issue(s, name, body):
    x, y = s.ops
    return f"""    theorem {name}(o: Rights, v: View, h: Access(o, v, {body}(v))):
        store(v).Issued({s.abi}, o, v, {body}(v))
    {{
        by c_wide(h, by c_fuse_at(h, v.gpr.{x.base}, {x.at}, v.gpr.{x.value}, v.gpr.{y.value}))
    }}"""


def checked(s):
    x, y = s.ops
    orig = s.original
    offset = s.row["lines"][-1]["offset"]
    return f"""    fn store(v: View) → Wide {{
        Wide::pair(v, Act::moved(v.gpr.{x.base}, bv({x.at}, 64)), v.gpr.{x.value}, v.gpr.{y.value})
    }}

    fn stage(v: View) → View {{ store(v).stage(v) }}

{issue(s, "issue", "body")}

    fn due(v: View) → List<Need> {{
        [Need::writes(store(v).address, 16), Need::uses(Feature::sse2), Need::uses(Feature::sse2),
            Need::uses(Feature::sse2)]
    }}

    theorem placed(v: View, us: ℕ → Undefined):
        Straight::prefix({orig}::lines, v, us, 3) =
            Some(Straight::returning_at(v.rip, {offset}, due(v), stage(v))) {{
        Refl()
    }}"""
