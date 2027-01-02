"""Regression checks for the C proof tactics, with no compiler required."""

import re
import tempfile
from pathlib import Path

import assignment_checks
import calculation_checks
import decoder_checks
import pick_checks
import definition_checks
import expression_checks
import syntax_checks
import record_checks
from field_checks import refuses
from k1 import ROOT, check
import spelling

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


SOURCE = """import examples::c::tactic::cells;
import examples::c::tactic::layout;
import examples::c::tactic::test;
import std::core::option;
import x86::Init::Basic;
import x86::Base::Bits;

namespace C::Store::Path::Refuse {
    theorem readonly(s: Space, p: Address, g: Region(s, p, 48, false)): Region(s, p, 8, true) { by c_region(g) }

    theorem too_far(s: Space, p: Address, g: Region(s, p, 24, true)): Region(s, offset(p, 17), 8, false) {
        by c_region(g)
    }

    theorem huge(s: Space, p: Address, g: Region(s, p, 24, true)): Region(s, offset(p, 2^64), 8, false) {
        by c_region(g)
    }

    theorem collide(p: Address): Separate(offset(offset(p, 24), 4), 8, offset(p, 35), 1) { by c_disjoint }

    theorem unknown(p, q: Address): Separate(p, 4, q, 8) { by c_disjoint }

    theorem forged(m: Pointers::Heap, p: Address, x: u64): Pointers::Holds(Pointers::scalar(m, p, 8, x), p, Some(p)) {
        by c_pointer
    }

    theorem torn(m: Pointers::Heap, p: Address, v: Pointer, x: u8):
        Pointers::Holds(Pointers::scalar(Pointers::assign(m, p, v), offset(p, 7), 1, x), p, v)
    {
        by c_pointer
    }

    theorem stale(m: Pointers::Heap, p: Address, x, y: u32):
        Pointers::Scalar(Pointers::scalar(Pointers::scalar(m, p, 4, x), p, 4, y), p, 4, x)
    {
        by c_value
    }

    theorem overlap(m: Pointers::Heap, p: Address, v: Pointer):
        Pointers::Preserves(m, Pointers::assign(m, offset(p, 3), v), p, 4)
    {
        by c_preserve
    }

    theorem damaged(m: Pointers::Heap, p: Address, v: Pointer, prior: Pointers::Holds(m, p, v), x: u8):
        Pointers::Holds(Bulk::snapshot(Pointers::scalar(m, p, 1, x), offset(p, 16), p, 8), offset(p, 16), v)
    {
        by c_follow(prior)
    }

    theorem incomplete(
        m: Pointers::Heap, p: Address, v: Pointer,
        prior: Pointers::Holds(m, p, v),
    ): Pointers::Holds(Bulk::snapshot(m, offset(p, 16), p, 7), offset(p, 16), v) {
        by c_follow(prior)
    }

    theorem wrong(
        s: Space, l: Object::Transfer::Layout(s), p: Address,
        h: l.at(p).to_nat() % 8 = 0,
    ): l.at(offset(p, 12)).to_nat() % 8 = 0 {
        by c_aligned(h)
    }

    theorem stronger(
        s: Space, l: Object::Transfer::Layout(s), p: Address,
        h: l.at(p).to_nat() % 4 = 0,
    ): l.at(offset(p, 8)).to_nat() % 8 = 0 {
        by c_aligned(h)
    }

    theorem wrap(
        s: Space, l: Object::Transfer::Layout(s), p: Address,
        h: l.at(p).to_nat() % 3 = 0,
    ): l.at(offset(p, 3)).to_nat() % 3 = 0 {
        by c_aligned(h)
    }

    theorem beyond(
        s: Space, l: Object::Transfer::Layout(s), p: Address,
        h: l.at(p).to_nat() + 32 <= 2^64,
    ): l.at(offset(p, 25)).to_nat() + 8 <= 2^64 {
        by c_extent(h)
    }

    theorem sign(x, y: u32, h: Bits::msb(x & y) = true): x.sign_bit() = true { c_sign(h) }
}
"""


MEMBERS = """import examples::c::tactic::container;
import examples::c::tactic::extend;
import x86::Thread::Pieces;

namespace C::Store::Subobject::Refuse {
    theorem narrowed(n: ℕ, small: n < 2 ^ 31): bv(n, 32).sresize(16) = bv(n, 16) { by c_sign_extend(small) }

    theorem too_large(n: ℕ, weak: n < 2 ^ 8): bv(n, 8).sresize(32) = bv(n, 32) { by c_sign_extend(weak) }

    theorem inside(p: Linear): (p + bv(24, 64)) - bv(8, 64) = p + bv(8, 64) { by c_address }

    theorem unrelated(p, q: Linear): p + bv(8, 64) = q + bv(8, 64) { by c_address }

    namespace Entry(s: Space, map: Object::Transfer::Layout(s), r: Range, q, a: Address) {
        theorem job(allowed: Source(r, q, 24, a)):
            map.at(q) + bv(16, 64).neg() = map.at(a)
        {
            by c_container(allowed)
        }

        theorem wrong_field(allowed: Source(r, q, 24, a)):
            map.at(q) + bv(16, 64).neg() = map.at(offset(a, 16))
        {
            by c_sibling(allowed)
        }

        theorem wrong_abi(allowed: Source(r, q, 248, a)):
            map.at(q) + bv(40, 64).neg() = map.at(offset(a, 136))
        {
            by c_sibling(allowed)
        }
    }
}
"""


COMPOUND = """import examples::c::tactic::compound;
import examples::c::tactic::initialized;
import examples::c::tactic::optional;
import std::core::option;

namespace C::Store::Pointers::Refuse {
    fn base → Address { (0, 0) }
    fn blank → Heap { λ _ => Cell::unknown }

    theorem missing: Scalar(blank, base, 1, 0) { by c_initialized }
    theorem typed: Scalar(assign(blank, base, None), base, 8, 0) { by c_initialized }
    theorem different: Scalar(scalar(blank, base, 1, 9), base, 1, 10) { by c_initialized }

    theorem damaged(s: Space, m: Heap, a: Address, p: Pointer, x: u8,
        live: Region(s, a, 8, false), old: Holds(m, a, p)):
        load_pointer(s, scalar(m, offset(a, 7), 1, x), a) = Some(p)
    {
        by c_deref(live, old)
    }

    theorem vanished(s: Space, m: Heap, a: Address, x: u32, f: Address → u32,
        live: Region(s, a, 8, false), old: Holds(m, a, None)):
        if_present(s, scalar(m, a, 4, x), a, f) = Some(None)
    {
        by c_optional(live, old)
    }

    theorem wrong_target(s: Space, m: Heap, a, p, q: Address, call: Address → u32,
        live: Region(s, a, 8, false), old: Holds(m, a, Some(p))):
        if_present(s, m, a, call) = Some(Some(call(q)))
    {
        by c_optional(live, old)
    }

    theorem partial(m: Heap, p: Address, x: u64, y: u8, old: Scalar(m, p, 8, x)):
        Scalar(scalar(m, offset(p, 7), 1, y), p, 8, x)
    {
        by c_reload(old)
    }

    theorem last_byte(s: Space, m: Heap, a, p: Address, x: u64,
        live: Through(s, a, p, 23, true), ptr: Holds(m, a, Some(p)), data: Scalar(m, offset(p, 16), 8, x)):
        modify(s, m, a, 16, 8, λ y => y + 1) = Some(scalar(m, offset(p, 16), 8, x + 1))
    {
        by c_rmw(live, ptr, data)
    }

    theorem too_short(s: Space, m: Heap, a, p: Address, x: u32,
        live: Through(s, a, p, 195, true), ptr: Holds(m, a, Some(p)), data: Scalar(m, offset(p, 192), 4, x)):
        load_field(s, m, a, 192, 4) = Some(x)
    {
        by c_field_load(live, ptr, data)
    }

    theorem readonly(s: Space, m: Heap, a, p: Address, x: u64,
        live: Through(s, a, p, 24, false), ptr: Holds(m, a, Some(p)), data: Scalar(m, offset(p, 16), 8, x)):
        modify(s, m, a, 16, 8, λ y => y + 1) = Some(scalar(m, offset(p, 16), 8, x + 1))
    {
        by c_rmw(live, ptr, data)
    }

    theorem wrong_amount(s: Space, m: Heap, a, p: Address, x: u64,
        live: Through(s, a, p, 24, true), ptr: Holds(m, a, Some(p)), data: Scalar(m, offset(p, 16), 8, x)):
        modify(s, m, a, 16, 8, λ y => y + 1) = Some(scalar(m, offset(p, 16), 8, x + 2))
    {
        by c_rmw(live, ptr, data)
    }
}
"""


ACROSS = """import examples::c::writes::touch;
import examples::c::tactic::across;
import examples::c::tactic::carry;
import examples::c::writes::block;
import std::core::option;
import std::data::list::list;

namespace C::Store::Writes::Across {
    theorem left(p, q: Address, h: Separate(p, 176, q, 472)):
        Separate(offset(offset(p, 136), 33), 8, offset(q, 32), 4) { by c_within(h) }

    theorem right(p, q: Address, h: Separate(p, 176, q, 35)):
        Separate(offset(offset(p, 136), 16), 8, offset(q, 32), 4) { by c_within(h) }

    theorem partial(m: Pointers::Heap, p, q: Address, h: Separate(q, 4, p, 119)):
        Pointers::Preserves(m, apply(m, prep(p)), q, 4) { by c_beyond(h) }

    theorem missing(m: Pointers::Heap, p, q, r: Address, h: Separate(q, 4, p, 120)):
        Pointers::Preserves(m, Pointers::assign(apply(m, prep(p)), r, None), q, 4) { by c_beyond(h) }

    theorem overlap(m: Pointers::Heap, p, q: Address, h: Separate(q, 4, p, 72),
        n: u32, start: Pointers::Scalar(m, q, 4, n)):
        Pointers::Scalar(apply(m, prep(p)), q, 4, n) { by c_across(start, h) }

    theorem before(m, u: Pointers::Heap, p: Address, a: Pointer,
        k: Pointers::Preserves(m, u, offset(p, 113), 24), h: Pointers::Holds(m, offset(p, 112), a)):
        Pointers::Holds(u, offset(p, 112), a) { by c_carry(k, h) }

    theorem after(m, u: Pointers::Heap, p: Address, a: Pointer,
        k: Pointers::Preserves(m, u, offset(p, 112), 23), h: Pointers::Holds(m, offset(p, 128), a)):
        Pointers::Holds(u, offset(p, 128), a) { by c_carry(k, h) }

    theorem lost(m, u: Pointers::Heap, p: Address, x: u32,
        k: Pointers::Preserves(m, u, offset(p, 16), 19), h: Pointers::Scalar(m, offset(p, 32), 4, x)):
        Pointers::Scalar(u, offset(p, 32), 4, x) { by c_retain(k, h) }
}
"""


INIT = """import examples::c::writes::client;
import examples::c::tactic::init;
import std::core::option;
import std::data::list::list;

namespace C::Source::Init::Test {
    theorem unknown(s: Store::Space, m: Store::Pointers::Heap, p: Store::Address):
        env(p, None).eval(s, m, scope, b"p->missing=done;") = Some(Store::Writes::apply(m, []))
    {
        by c_init(Triv, Triv)
    }

    theorem type(s: Store::Space, m: Store::Pointers::Heap, p: Store::Address):
        env(p, None).eval(s, m, scope, b"p->data=done;") = Some(Store::Writes::apply(m, []))
    {
        by c_init(Triv, Triv)
    }

    theorem silent(s: Store::Space, m: Store::Pointers::Heap, p: Store::Address):
        env(p, None).eval(s, m, scope, b"p->notify=0;") = Some(Store::Writes::apply(m, []))
    {
        by c_init(Triv, Triv)
    }

    theorem wrong_callback(s: Store::Space, m: Store::Pointers::Heap, p: Store::Address, cb: Store::Pointer,
        g: Store::Region(s, p, 24, true)):
        env(p, cb).eval(s, m, scope, b"p->notify=done;")
        = Some(Store::Writes::apply(m, [Store::Writes::ptr(Store::offset(p, 8), None)]))
    {
        by c_init(by c_writes(g), Triv)
    }
}
"""


TRACES = """import examples::c::writes::sequence;
import examples::c::tactic::trace;
import examples::c::tactic::grants;
import std::core::option;
import std::data::list::list;

namespace C::Store::Writes::Invalid {
    theorem short(s: Space, p, q: Address, g: Region(s, p, 72, true), h: Region(s, q, 35, true)):
        Grants(s, Test::effect(p, q, 0)) { by c_both(g, h) }

    theorem stray(s: Space, p, q, r: Address, g: Region(s, p, 128, true), h: Region(s, q, 848, true)):
        Grants(s, Test::effect(p, r, 0)) { by c_both(g, h) }

    theorem swapped(s: Space, p, q: Address, g: Region(s, p, 72, true), h: Region(s, q, 36, true)):
        Grants(s, Test::effect(q, p, 0)) { by c_both(g, h) }

    theorem alias(s: Space, m: Pointers::Heap, p, q: Address, x: u32,
        g: Region(s, p, 128, true), h: Region(s, q, 848, true), old: Pointers::Scalar(m, offset(q, 32), 4, x)):
        trace(s, m, Test::block(p, q)) = Some(Test::effect(p, q, x))
    {
        by c_trace(by c_both(g, h), ⟨by c_reload(old), Triv⟩)
    }

    theorem byte(s: Space, m: Pointers::Heap, p: Address, x: u32,
        g: Region(s, p, 4, true), old: Pointers::Scalar(m, p, 4, x)):
        trace(s, m, [set(word(offset(p, 3), 1, 9)), bump(p, 4, true)])
        = Some([word(offset(p, 3), 1, 9), word(p, 4, x + 1)])
    {
        by c_trace(by c_writes(g), ⟨by c_reload(old), Triv⟩)
    }

    theorem prestate(s: Space, m: Pointers::Heap, p: Address, x: u32,
        g: Region(s, p, 4, true), old: Pointers::Scalar(m, p, 4, x)):
        trace(s, m, [bump(p, 4, true), bump(p, 4, true)]) = Some([word(p, 4, x + 1), word(p, 4, x + 1)])
    {
        by c_trace(by c_writes(g), ⟨old, by c_reload(old), Triv⟩)
    }

    theorem direction(s: Space, m: Pointers::Heap, p: Address, x: u32,
        g: Region(s, p, 4, true), old: Pointers::Scalar(m, p, 4, x)):
        trace(s, m, [bump(p, 4, false)]) = Some([word(p, 4, x + 1)])
    {
        by c_trace(by c_writes(g), ⟨old, Triv⟩)
    }

    theorem order(s: Space, m: Pointers::Heap, p: Address, g: Region(s, p, 8, true)):
        trace(s, m, [set(ptr(p, None)), set(word(p, 4, 0))]) = Some([word(p, 4, 0), ptr(p, None)])
    {
        by c_trace(by c_writes(g), Triv)
    }
}
"""


SPANS = """import examples::c::tactic::span;
import examples::c::tactic::cells;
import std::core::option;
import std::data::list::list;

namespace C::Store::Writes::Wrong {
    fn mixed(p: Address, q: Pointer) → List<Put> {
        [ptr(offset(offset(p, 88), 16), q), word(offset(p, 8), 4, 7)]
    }

    theorem past(s: Space, p: Address, v: Pointer, g: Region(s, p, 111, true)):
        Grants(s, mixed(p, v)) { by c_writes(g) }

    theorem extra(s: Space, p: Address, v: Pointer):
        Region(s, p, 128, true) ↔ Grants(s, mixed(p, v)) { by c_span }

    theorem unmapped(s: Space, p, q: Address, g: Region(s, p, 128, true)):
        Grants(s, [ptr(p, Some(q)), ptr(q, None)]) { by c_writes(g) }

    theorem readonly(s: Space, p: Address, g: Region(s, p, 128, false)):
        Grants(s, mixed(p, None)) { by c_writes(g) }

    theorem torn(m: Pointers::Heap, p: Address, v: Pointer):
        Pointers::Holds(apply(m, [ptr(p, v), word(offset(p, 7), 1, 0)]), p, v) { by c_pointer }

    theorem changed(m: Pointers::Heap, p: Address):
        Pointers::Scalar(apply(m, [word(p, 8, 0), ptr(p, None)]), p, 8, 0) { by c_value }

    theorem overlap(m: Pointers::Heap, p: Address):
        Pointers::Preserves(m, apply(m, mixed(p, None)), offset(p, 111), 8) { by c_preserve }
}
"""

RESTORE = """import examples::c::tactic::stack;
import examples::c::tactic::abi;
import x86::Thread::Ranges;
import std::data::list::list;
import x86::Thread::Calls;
import x86::Thread::Pieces;
import x86::Thread::View::{ View };

namespace C::Object::Work::Refuse {
    fn spilled(v: View) → List<Linear> { [v.gpr.rbp, v.gpr.rbx] }

    theorem swapped(v: View, o: Rights, m: Bytewise, h: Home(o, v, spilled(v), m)):
        Pop(o, m, v.gpr.rsp - bv(8, 64), v.gpr.rbx) { by c_pop(h) }

    theorem missing(v: View, o: Rights, m: Bytewise, h: Home(o, v, spilled(v), m)):
        Pop(o, m, v.gpr.rsp - bv(16, 64), v.gpr.r15) { by c_pop(h) }

    theorem short(v: View, o: Rights, m: Bytewise, h: Home(o, v, spilled(v), m)):
        Pop(o, m, v.gpr.rsp - bv(8, 64), v.returnTo()) { by c_return(h) }

    theorem long(v: View, o: Rights, m: Bytewise, h: Home(o, v, spilled(v), m)):
        Pop(o, m, v.gpr.rsp + bv(8, 64), v.returnTo()) { by c_return(h) }

    theorem straddle(v: View): Separate(v, spilled(v), Range::mk(v.gpr.rsp - bv(24, 64), 9)) { by c_stack }

    theorem nested(v: View): Separate(v, spilled(v), Range::mk(v.gpr.rsp + bv(7, 64), 1)) { by c_stack }

    theorem temporary(t: Target, v, w: View, ret: HasReturned(v, w), more: extra(t, w) = extra(t, v)):
        w.gpr.rax = v.gpr.rax { by c_abi(ret, more) }

    theorem argument(v, w: View, ret: HasReturned(v, w), more: extra(Target::sysv, w) = extra(Target::sysv, v)):
        w.gpr.rdi = v.gpr.rdi { by c_abi(ret, more) }

    theorem volatile(v, w: View, ret: HasReturned(v, w), more: extra(Target::windows, w) = extra(Target::windows, v)):
        w.gpr.rbx = v.gpr.rbx ∧ w.gpr.rcx = v.gpr.rcx { by c_abi(ret, more) }

    theorem same_stack(v, w: View, ret: HasReturned(v, w), more: extra(Target::windows, w) = extra(Target::windows, v)):
        w.gpr.rsp = v.gpr.rsp { by c_abi(ret, more) }
}
"""


WORDS = """import examples::c::tactic::normalize;
import std::tactic::bv_decide;

namespace C::Source::Scalar::Refuse {
    fn y → Expr { Expr::first(false) }
    fn one → Expr { Expr::number(false, 1) }
    fn maximum → Expr { Expr::number(false, 0x7fffffff) }

    theorem changed: Identity(Expr::two(Binary::add, y, one)) { λ i => by c_byte(i) }

    theorem undefined: Identity(Expr::two(Binary::add, Expr::two(Binary::add, y, maximum), one)) {
        λ i => by c_byte(i)
    }

    theorem condition: Identity(Expr::branch(Expr::two(Binary::equal, y, Expr::number(false, 0)), one, y)) { by c_identity }
}
"""


ACTIVATION = """import examples::c::tactic::activation;
import std::data::list::list;
import x86::Thread::Calls;
import x86::Thread::View::{ View };

namespace C::Object::Work::RefuseFrame {
    fn short → Activation { Activation::mk(Target::windows, λ v => [v.gpr.rbx], 16, λ _ _ => []) }
    fn odd → Activation { Activation::mk(Target::sysv, λ v => [v.gpr.rbx, v.gpr.r14], 0, λ _ _ => []) }
    fn wraps → Activation { Activation::mk(Target::sysv, λ v => [v.gpr.rbx], 2^64 - 16, λ _ _ => []) }
    fn overlaps → Activation { Activation::mk(Target::windows, λ v => [v.gpr.rbx], 2^64, λ _ _ => []) }

    theorem home(v: View): Fits(short, v) { by c_activation(v) }
    theorem align(v: View): Fits(odd, v) { by c_activation(v) }
    theorem slot(v: View): Fits(wraps, v) { by c_activation(v) }
    theorem shadow(v: View): Fits(overlaps, v) { by c_activation(v) }
}
"""


PROJECTION = """import examples::c::writes::projection;
import std::core::option;
import std::data::list::list;
import x86::Thread::Pieces;

namespace C::Store::Writes::Example::Refuse(s: Space, map: Object::Transfer::Layout(s), p: Address) {
    theorem moved(v: Pointer): map.lower([ptr(offset(offset(p, 24), 8), v)]) =
        [Object::Effect::Put::mk(map.at(p) + bv(31, 64), 8, map.encode(v))]
    { by c_lower }

    theorem value(v, other: Pointer): map.lower([ptr(p, v)]) =
        [Object::Effect::Put::mk(map.at(p), 8, map.encode(other))]
    { by c_lower }

    theorem size(n: u32): map.lower([word(p, 4, n)]) =
        [Object::Effect::Put::mk(map.at(p), 8, 0)]
    { by c_lower }

    theorem base(q: Address, n: u32): map.lower([word(p, 4, n)]) =
        [Object::Effect::Put::mk(map.at(q), 4, n)]
    { by c_lower }

    theorem omitted(v: Pointer, n: u32): map.lower(write(p, v, n)) =
        [Object::Effect::Put::mk(map.at(p) + bv(32, 64), 8, map.encode(v))]
    { by c_lower }

    theorem swapped(v: Pointer, n: u32): map.lower(write(p, v, n)) =
        [Object::Effect::Put::mk(map.at(p), 4, n),
            Object::Effect::Put::mk(map.at(p) + bv(32, 64), 8, map.encode(v))]
    { by c_lower }
}
"""


OUTPUTS = """import examples::c::tactic::access;
import examples::c::tactic::store_bytes;
import x86::Thread::Tree;
import std::data::list::list;
import x86::Thread::Pieces;
import x86::Thread::Ranges;

namespace C::Object::Effect::Refuse {
    theorem byte({ o: Rights }, a: Linear, p: o.Writes(Range::mk(a, 24))):
        MayWrite(o, [Put::mk(a + bv(17, 64), 8, a)])
    { by c_output(p) }

    theorem other({ o: Rights }, a, b: Linear, p: o.Writes(Range::mk(a, 8))):
        MayWrite(o, [Put::mk(b, 8, a)])
    { by c_output(p) }

    theorem below({ o: Rights }, a: Linear, p: o.Writes(Range::mk(a, 32))):
        MayWrite(o, [Put::mk(a - bv(1, 64), 8, a)])
    { by c_output(p) }

    theorem hole(a: Linear):
        CoveredBytes([Range::mk(a, 7), Range::mk(a + bv(8, 64), 9)], [Range::mk(a, 16)])
    { by c_store_bytes }

    theorem overlap(a: Linear):
        CoveredBytes([Range::mk(a, 8), Range::mk(a + bv(7, 64), 8)], [Range::mk(a, 16)])
    { by c_store_bytes }

    theorem repeat(a: Linear):
        CoveredBytes([Range::mk(a, 8), Range::mk(a, 8)], [Range::mk(a, 16)])
    { by c_store_bytes }

    theorem short_high(a: Linear):
        CoveredBytes([Range::mk(a + bv(12, 64), 3), Range::mk(a + bv(8, 64), 4)],
            [Range::mk(a + bv(8, 64), 8)])
    { by c_store_bytes }

    theorem foreign(a, b: Linear):
        CoveredBytes([Range::mk(a, 8), Range::mk(b + bv(8, 64), 8)], [Range::mk(a, 16)])
    { by c_store_bytes }

    theorem short_range(a: Linear):
        Covered([Range::mk(a, 15)], [Put::mk(a, 8, a), Put::mk(a + bv(8, 64), 8, a)])
    { by c_footprint }

    theorem touches_gap(a: Linear):
        Covered([Range::mk(a, 4), Range::mk(a + bv(8, 64), 24)], [Put::mk(a + bv(7, 64), 8, a)])
    { by c_footprint }

    theorem end_of_second(a: Linear):
        Covered([Range::mk(a, 4), Range::mk(a + bv(8, 64), 23)], [Put::mk(a + bv(24, 64), 8, a)])
    { by c_footprint }

    theorem unrelated(a, b: Linear):
        Covered([Range::mk(a, 16)], [Put::mk(b + bv(8, 64), 8, a)])
    { by c_footprint }

    theorem both({ o: Rights }, a: Linear, p: o.Writes(Range::mk(a, 8)), q: o.Writes(Range::mk(a, 12))):
        MayWrite(o, [Put::mk(a + bv(5, 64), 8, a), Put::mk(a, 8, a)])
    { by c_outputs(p, q) }

    theorem third({ o: Rights }, a, b, c: Linear, p: o.Writes(Range::mk(a, 8)), q: o.Writes(Range::mk(b, 8))):
        MayWrite(o, [Put::mk(a, 8, a), Put::mk(c, 8, b)])
    { by c_outputs(p, q) }

    theorem fused({ o: Rights }, a: Linear, p: o.Writes(Range::mk(a, 103))):
        Need::Met(o, Need::writes(a + bv(88, 64), 16))
    { by c_write(p) }

    theorem load({ o: Rights }, a: Linear, p: o.Reads(Range::mk(a, 127))):
        Need::Met(o, Need::reads(a + bv(88, 64) + bv(32, 64), 8))
    { by c_read(p) }

    theorem neighbor(a: Linear): Range::mk(a + bv(112, 64), 17).Inside(Range::mk(a, 128)) {
        by c_inside
    }

    theorem mixed({ o: Rights }, a, b, c: Linear, g: Tactic::Access::Writable(o,
        [Range::mk(a, 35), Range::mk(b, 8), Range::mk(c, 8)])):
        MayWrite(o, [Put::mk(b, 8, a), Put::mk(c, 8, b), Put::mk(a + bv(32, 64), 4, 7)])
    { by c_may_write(g) }
}
"""


KEEP = """import examples::c::queue::insert;
import examples::c::tactic::link_keep;
import std::core::bool;
import std::core::option;

namespace C::Source::Links::Queue::Refuse(
    { w: World }, { m, out: Store::Pointers::Heap }, { h, n, p, t: Store::Address },
    step: Effect(w, roles(h, n, t, h), m, out, at_tail),
    r: Record(w, p, true), layout: Layout(w), old: Edge(m, p, p),
) {
    theorem sentinel(a: p ≠ n, b: p ≠ t): Store::Pointers::Holds(out, Store::offset(p, 8), Some(p)) {
        c_links_keep(step, r, layout.prev, old.prev, And::mk(a, b))
    }

    theorem tail(a: p ≠ n, b: h ≠ p): Store::Pointers::Holds(out, Store::offset(p, 0), Some(p)) {
        c_links_keep(step, r, layout.next, old.next, And::mk(b, a))
    }

    theorem fresh(a: p ≠ t, b: h ≠ p): Store::Pointers::Holds(out, Store::offset(p, 0), Some(p)) {
        c_links_keep(step, r, layout.next, old.next, And::mk(a, b))
    }

    theorem symbols(a: t ≠ n): Store::Pointers::Holds(out, Store::offset(p, 8), Some(p)) {
        c_links_keep(step, r, layout.prev, old.prev, a)
    }
}
"""


INTERACT = """import examples::c::control::tests;
import examples::c::tactic::interact;
import std::core::result;
import std::core::bool;

namespace C::Source::Control::Test {
    theorem skipped(x: ℕ): IsTrace(calls, body.execute(machine, x), TRet(Ok(x))) {
        by c_interact
    }

    theorem stale(x, y: ℕ): IsTrace(calls, body.execute(machine, x),
        TAns((true, x), (true, y), TCall((false, x))))
    {
        by c_interact
    }

    theorem fallthrough(x, y, z: ℕ): IsTrace(calls, body.execute(machine, x),
        TAns((true, x), (true, y), TAns((false, y), (true, z), TRet(Ok(z + 1)))))
    {
        by c_interact
    }

    theorem missed_fault(x, y, z: ℕ): IsTrace(calls, body.execute(machine, x),
        TAns((true, x), (true, y), TAns((false, y), (false, z), TRet(Ok(z)))))
    {
        by c_interact
    }

    theorem wrong_branch(x, y: ℕ): IsTrace(calls, body.execute(machine, x),
        TAns((true, x), (false, y), TCall((false, y))))
    {
        by c_interact
    }

    theorem vacuous(x: ℕ): IsTrace(calls, body.execute(machine, x), TEnd) {
        by c_interact
    }

    theorem cut(x: ℕ): IsTrace(calls, (Cut: ITree<Result<ℕ, ℕ>>(calls)), TRet(Ok(x))) {
        by c_interact
    }
}
"""


ITERATE = """import examples::c::control::tests;
import examples::c::control::again;
import examples::c::control::forever;
import examples::c::control::loops;
import examples::c::tactic::iterate;
import std::core::result;
import std::core::bool;

namespace C::Source::Control::Test {
    theorem no_progress(x: ℕ): Program::Produces(calls, spin.program(machine, x), TEnd) {
        by c_iterate(2)
    }

    theorem escaped(x: ℕ): Program::Produces(calls, spin.program(machine, x), TRet(Ok(Exit::normal(x)))) {
        by c_iterate(2)
    }

    theorem too_soon(x, y: ℕ): Program::Produces(calls, wait.program(machine, x),
        TAns((true, x), (true, y), TCall((true, y + 1))))
    {
        by c_iterate(1)
    }

    theorem stale_test(x, y: ℕ): Program::Produces(calls, wait.program(machine, x),
        TAns((true, x), (false, y), TRet(Ok(Exit::normal(x)))))
    {
        by c_iterate(1)
    }

    theorem missed_init(x: ℕ): Program::Produces(calls, counted.program(machine, x), TCall((true, x))) {
        by c_iterate(1)
    }

    theorem missed_step(x, y, z: ℕ): Program::Produces(calls, counted.program(machine, x),
        TAns((true, x + 1), (true, y), TAns((false, y), (true, z), TCall((true, z)))))
    {
        by c_iterate(2)
    }

    theorem extra_step(x, y, z: ℕ): Program::Produces(calls, counted.program(machine, x),
        TAns((true, x + 1), (true, y), TAns((false, y), (false, z), TRet(Ok(Exit::normal(z + 2))))))
    {
        by c_iterate(2)
    }

    theorem outer_break(x, y: ℕ): Program::Produces(calls, nested.program(machine, x),
        TAns((true, x), (true, y), TRet(Ok(Exit::returned(y)))))
    {
        by c_iterate(2)
    }

    theorem missed_error(x, y: ℕ): Program::Produces(calls, double.program(machine, x),
        TAns((true, x), (false, y), TRet(Ok(Exit::normal(y)))))
    {
        by c_iterate(2)
    }
}
"""


THEN = """import examples::c::control::tests;
import examples::c::control::forever;
import examples::c::control::again;
import examples::c::tactic::then;
import std::core::bool;
import std::core::result;

namespace C::Source::Control::Test {
    theorem restarted(x, y, z: ℕ):
        Program::Produces(calls, Stmt::seq(wait, wait).program(machine, x),
            TAns((true, x), (false, y), TAns((true, x), (false, z), TRet(Ok(Exit::normal(z))))))
    {
        by c_then(all_waits(x, [], y), Refl(), all_waits(x, [], z))
    }

    theorem returned(x, y, z, u, v, w: ℕ):
        Program::Produces(calls, Stmt::seq(nested, wait).program(machine, x),
            TAns((true, x), (true, y), TAns((false, y + 1), (true, z),
            TAns((true, z), (false, u), TAns((false, u + 1), (false, v),
            TAns((true, v), (false, w), TRet(Ok(Exit::normal(w)))))))))
    {
        by c_then(two_passes(x, y, z, u, v), Refl(), all_waits(v, [], w))
    }

    theorem recovered(x, y, z, u, v: ℕ):
        Program::Produces(calls, Stmt::seq(double, wait).program(machine, x),
            TAns((true, x), (true, y), TAns((false, y), (false, z),
            TAns((true, z), (false, u), TAns((true, u), (false, v), TRet(Ok(Exit::normal(v))))))))
    {
        by c_then(failed(x, y, z, u), Refl(), all_waits(u, [], v))
    }
}
"""


SAFE = """import examples::c::control::universal;
import examples::c::control::forever;
import examples::c::control::again;
import examples::c::control::tests;
import examples::c::tactic::postcondition;
import std::core::logic;
import std::core::bool;
import std::core::option;

namespace C::Source::Control::Test {
    theorem extra(x: ℕ): spin.Safe(machine, Contract::none(calls), x, Post::procedure(λ _ => Unit)) {
        by c_safe([λ _ => Unit, λ _ => Unit], ⟨Triv, λ _ _ => Triv⟩)
    }

    theorem no_inv(x: ℕ):
        Stmt::seq(Stmt::leave, spin).Safe(machine, Contract::none(calls), x, Post::procedure(λ _ => Unit))
    {
        by c_safe([], Triv)
    }

    theorem unreachable(x: ℕ): Stmt::leave.Safe(machine, Contract::none(calls), x,
        Post::procedure(λ _ => Empty))
    {
        by c_safe([], Triv)
    }

    theorem unsafe(x: ℕ): Stmt::act(Op::invalid).Safe(machine, Contract::none(calls), x,
        Post::procedure(λ _ => Unit))
    {
        by c_safe([], Triv)
    }

    theorem false_guard(x: ℕ): wait.Safe(machine, Contract::none(calls), x, Post::procedure(λ _ => Empty)) {
        by c_safe([λ _ => Unit], ⟨Triv, λ _ _ => ⟨Triv, λ a _ => match a {
            (true, _) => Triv,
            (false, _) => Triv,
        }⟩⟩)
    }

    theorem no_rights(x: ℕ): wait.Safe(machine, Contract::mk(λ _ _ => Unit, λ _ => Empty), x,
        Post::procedure(λ _ => Unit))
    {
        by c_safe([λ _ => Unit], ⟨Triv, λ _ _ => ⟨Triv, λ a _ => match a {
            (true, _) => Triv,
            (false, _) => Triv,
        }⟩⟩)
    }
}
"""


LINK_FRAMES = """import examples::c::post::words;
import examples::c::tactic::link_frames;
import std::data::list::list;
import x86::Thread::Calls;
import x86::Thread::Pieces;
import x86::Thread::View::{ View };

namespace C::Source::Links::Queue::Refuse {
    fn omit → Trace { [prev(0, 1), next(2, 1), prev(1, 2)] }
    fn repeat → Trace { [prev(0, 1), next(2, 1), prev(1, 2), prev(1, 2)] }
    fn stray → Trace { [next(0, 1), ..publish] }
}

namespace C::Source::Links::Queue::Refuse(
    { w: World }, { env: Names }, { m, out: Store::Pointers::Heap },
    step: Effect(w, env, m, out, at_tail),
    { own: Rights }, { v: View }, { spill: List<Linear> }, { map: Object::Transfer::Layout(w.space) },
    { bytes: Bytewise }, f: Object::Work::Frames(own, v, spill, w.space, map, m, bytes),
) {
    fn result(edits: Trace) → Sort {
        Object::Work::Frames(own, v, spill, w.space, map, out, Object::Transfer::patch(bytes, λ i => map.at(env(i)), edits))
    }

    theorem missing: result(step, f, omit) { by c_link_frames(step, f, omit) }

    theorem twice: result(step, f, repeat) { by c_link_frames(step, f, repeat) }

    theorem outside: result(step, f, stray) { by c_link_frames(step, f, stray) }
}
"""


ENTRIES = """import examples::c::tactic::entries;
import std::core::option;
import x86::Thread::Calls;
import x86::Thread::Pieces;
import x86::Thread::View::{ View };

namespace C::Object::Work::Entries::Refuse {
    fn target(good: View, _z: View, pc: Linear) → View { good with { rip = pc } }
    fn stack(good: View, z: View, _pc: Linear) → View { good with { gpr = good.gpr with { rsp = z.gpr.rsp } } }
    fn skipped(good: View, z: View, _pc: Linear) → View { good with { mem = z.mem } }
    fn argument(good: View, z: View, _pc: Linear) → View { good with { gpr = good.gpr with { rdi = z.gpr.rsi } } }
    fn pointer(good: View, z: View, _pc: Linear) → View { good with { gpr = good.gpr with { rbx = z.gpr.rax } } }
    fn clobber(good: View, z: View, _pc: Linear) → View { good with { gpr = good.gpr with { r12 = z.gpr.rax } } }
}

namespace C::Object::Work::Entries::Refuse(
    own: Rights, edge: Reloc::Edge, pc: Linear, z: View, up: z.flags.df = false,
    room: Returning::At(own, edge, pc, z.gpr.rsp),
) {
    theorem elsewhere: Call(own, edge, pc, z, target(entered(edge, pc, z), z, pc)) { by c_unary(up, room) }
    theorem wrong_depth: Call(own, edge, pc, z, stack(entered(edge, pc, z), z, pc)) { by c_unary(up, room) }
    theorem no_write: Call(own, edge, pc, z, skipped(entered(edge, pc, z), z, pc)) { by c_unary(up, room) }
    theorem wrong_arg: Call(own, edge, pc, z, argument(entered(edge, pc, z), z, pc)) { by c_unary(up, room) }
    theorem lost: Call(own, edge, pc, z, pointer(entered(edge, pc, z), z, pc)) { by c_unary(up, room) }
    theorem saved: Call(own, edge, pc, z, clobber(entered(edge, pc, z), z, pc)) { by c_unary(up, room) }
}

namespace C::Store::RefuseTarget(
    s: Space, map: Object::Transfer::Layout(s), m: Pointers::Heap, raw: Bytewise, p, q: Address,
    image: map.RepresentsPointers(m, raw), stored: Pointers::Holds(m, offset(p, 16), Some(q)),
) {
    theorem too_short(live: Region(s, p, 23, true)):
        raw.word(64, 8, map.at(offset(p, 16))) = map.at(q) { by c_target(image, stored, live, Refl()) }

    theorem no_room(live: Region(s, p, 16, false)):
        raw.word(64, 8, map.at(offset(p, 16))) = map.at(q) { by c_target(image, stored, live, Refl()) }
}"""


PROTOCOL = """import examples::c::threadpool::broken;
import examples::c::tactic::prepend;
import std::data::list::list;
import std::core::bool;
import std::core::result;
import std::core::logic;

namespace C::Source::Worker::Monitor {
    theorem short: worker.Safe(operations.logical(), contract, flags(Held::neither),
        Control::Post::procedure(holds(Held::neither)))
    {
        by c_protocol(transitions, Refl(), [global])
    }

    theorem long: worker.Safe(operations.logical(), contract, flags(Held::neither),
        Control::Post::procedure(holds(Held::neither)))
    {
        by c_protocol(transitions, Refl(), [global, global, global])
    }

    theorem inner: worker.Safe(operations.logical(), contract, flags(Held::neither),
        Control::Post::procedure(holds(Held::neither)))
    {
        by c_protocol(transitions, Refl(), [global, local])
    }

    theorem outer: worker.Safe(operations.logical(), contract, flags(Held::neither),
        Control::Post::procedure(holds(Held::neither)))
    {
        by c_protocol(transitions, Refl(), [Held::neither, global])
    }

    theorem wrong_return: worker.Safe(operations.logical(), contract, flags(Held::neither),
        Control::Post::procedure(holds(local)))
    {
        by c_protocol(transitions, Refl(), [global, global])
    }

    theorem wrong_lock: act(Action::unlock(Mutex::loop)).Safe(operations.logical(), contract,
        flags(global), Control::Post::procedure(holds(Held::neither)))
    {
        by c_protocol(transitions, Refl(), [])
    }

    theorem omit(tr: Path, h: IsTrace(events, Ret(Ok(Control::Exit::normal(flags(global)))), tr)):
        IsTrace(events, Vis(Event::perform(Action::work, flags(global)),
            λ _ => Ret(Ok(Control::Exit::normal(flags(global))))), tr)
    {
        by c_prepend(h)
    }

    theorem change(tr: Path, h: IsTrace(events, Ret(Ok(Control::Exit::normal(flags(global)))), tr)):
        IsTrace(events, Vis(Event::perform(Action::lock(Mutex::pool), flags(Held::neither)),
            λ _ => Ret(Ok(Control::Exit::normal(flags(global))))), perform(Action::lock(Mutex::loop), Held::neither, tr))
    {
        by c_prepend(h)
    }
}"""


CYCLES = """import examples::c::threadpool::schedule;
import examples::c::tactic::again;
import std::core::bool;
import std::core::logic;

namespace C::Source::Worker::Monitor {
    theorem missing_wait(tr: Path, h: Serving(tr)):
        Serving(ask(Test::empty(ListId::ready), true, tr))
    {
        by c_nested(h)
    }

    theorem sleeping_locked(tr: Path, h: Serving(tr)):
        Serving(ask(Test::empty(ListId::ready), true, perform(Action::change(Counter::idle, true), global,
            perform(Action::wait, global, TAns(Event::sleeping(flags(global)), Triv,
                perform(Action::change(Counter::idle, false), global, tr))))))
    {
        by c_nested(h)
    }

    theorem bypass(tr: Path, h: Serving(tr)): Serving(marker(false, ask(Test::saturated, true, tr))) {
        by c_again(h)
    }

    theorem wrong_continue(tr: Path, h: Serving(tr)): Serving(ready(true, tr)) {
        by c_again(h)
    }

    theorem other_state(tr: Path, h: Serving(tr)): Serving(slow(Pending::empty, tr)) {
        by c_again_at(h, dispatch, flags(local), slow_job(tr))
    }

    theorem lost_suffix(tr: Path, h: Serving(tr)): Serving(slow(Pending::wake, tr)) {
        by c_again_at(h, dispatch, flags(global), tr)
    }

    theorem other_code(tr: Path, h: Serving(tr)): Serving(slow(Pending::queued, tr)) {
        by c_again_at(h, shutdown, flags(global), slow_job(tr))
    }

    theorem doubled(tr: Path, h: Serving(tr)): Serving(slow(Pending::empty, tr)) {
        by c_again_at(h, dispatch, flags(global), slow_job(slow_job(tr)))
    }
}"""


SHORT = """import examples::c::tactic::short;
import std::core::bool;
import std::core::result;
import std::data::list::list;

namespace C::Source::Control::Short::Refuse {
    fn guard → Logic<Bool> { Logic::either(Logic::atom(true), Logic::opposite(Logic::atom(false))) }
}

namespace C::Source::Control::Short::Refuse({ e: Events }, { F: Sort },
    ask: Bool → ℕ → ITree<Result<Bool × ℕ, F>>(e)) {
    theorem fewer(left: ask(true, 0) = Ret(Ok((false, 0)))):
        guard.run(ask)(0) = Ret(Ok((false, 0))) {
        by c_short([false], ⟨left, Refl()⟩)
    }

    theorem extra(left: ask(true, 0) = Ret(Ok((true, 0)))):
        guard.run(ask)(0) = Ret(Ok((true, 0))) {
        by c_short([true, false], ⟨left, Refl()⟩)
    }

    theorem answer(left: ask(true, 0) = Ret(Ok((false, 0)))):
        guard.run(ask)(0) = Ret(Ok((true, 0))) {
        by c_short([true], ⟨left, Refl()⟩)
    }

    theorem inverted(left: ask(true, 0) = Ret(Ok((false, 0))), right: ask(false, 0) = Ret(Ok((true, 0)))):
        guard.run(ask)(0) = Ret(Ok((true, 0))) {
        by c_short([false, true], ⟨left, right, Refl()⟩)
    }

    theorem stale(left: ask(true, 0) = Ret(Ok((false, 1))), right: ask(false, 0) = Ret(Ok((true, 2)))):
        guard.run(ask)(0) = Ret(Ok((false, 2))) {
        by c_short_steps([(false, 1), (true, 2)], ⟨left, right, Refl()⟩)
    }

    theorem changed(left: ask(true, 0) = Ret(Ok((true, 1)))):
        guard.run(ask)(0) = Ret(Ok((true, 0))) {
        by c_short_steps([(true, 1)], ⟨left, Refl()⟩)
    }

    theorem wrong_atom(left: ask(false, 0) = Ret(Ok((true, 0)))):
        guard.run(ask)(0) = Ret(Ok((true, 0))) {
        by c_short([true], ⟨left, Refl()⟩)
    }

    theorem fault(err: F, left: ask(true, 0) = Ret(Err(err))):
        guard.run(ask)(0) = Ret(Ok((true, 0))) {
        by c_short([true], ⟨left, Refl()⟩)
    }
}
"""


STEPS = """import examples::c::tactic::steps;
import std::core::bool;
import std::core::option;
import std::core::result;
import std::data::list::list;

namespace C::Source::Control::Straight::Refuse(
    { e: Events }, ops: Machine<Bool, Bool, ℕ, ℕ>(e), rest: Stmt<Bool, Bool>,
) {
    theorem skipped(h: ops.act(true, 0) = Ret(Ok(1))):
        Stmt::seq(Stmt::act(true), rest).layer(ops)(0) = rest.layer(ops)(0) {
        by c_steps([], Refl())
    }

    theorem stale(h: ops.act(true, 0) = Ret(Ok(1)), k: ops.act(false, 0) = Ret(Ok(2))):
        Stmt::seq(Stmt::act(true), Stmt::seq(Stmt::act(false), rest)).layer(ops)(0) = rest.layer(ops)(2) {
        by c_steps([1, 2], ⟨h, k, Refl()⟩)
    }

    theorem enter(h: ops.test(true, 0) = Ret(Ok((true, 1)))):
        Stmt::seq(Stmt::loop(Cycle::before(Some(true), None), Stmt::leave), rest).layer(ops)(0) = rest.layer(ops)(1) {
        by c_steps([1], ⟨h, Refl()⟩)
    }

    theorem taken(h: ops.test(true, 0) = Ret(Ok((true, 1)))):
        Stmt::seq(Stmt::branch(true, Stmt::leave, Stmt::skip), rest).layer(ops)(0) = rest.layer(ops)(1) {
        by c_steps([1], ⟨h, Refl()⟩)
    }

    theorem visible(c: e.Cmd, k: e.Resp(c) → ITree<Result<ℕ, ℕ>>(e), h: ops.act(true, 0) = Vis(c, k)):
        Stmt::seq(Stmt::act(true), rest).layer(ops)(0) = rest.layer(ops)(0) {
        by c_steps([0], ⟨h, Refl()⟩)
    }

    theorem breaks(n: ℕ): Stmt::seq(Stmt::stop, rest).layer(ops)(n) = rest.layer(ops)(n) {
        by c_steps([n], ⟨Refl(), Refl()⟩)
    }

    theorem error(h: ops.act(true, 0) = Ret(Err(0))):
        Stmt::seq(Stmt::act(true), rest).layer(ops)(0) = rest.layer(ops)(0) {
        by c_steps([0], ⟨h, Refl()⟩)
    }

    theorem wrong(h: ops.act(true, 0) = Ret(Ok(1))):
        Stmt::seq(Stmt::act(true), rest).layer(ops)(0) = rest.layer(ops)(0) {
        by c_steps([1], ⟨h, Refl()⟩)
    }
}
"""


START = """import examples::c::tactic::start_tests;
import std::core::bool;

namespace C::Source::Control::Prefix::Test(
    rest: Stmt<Bool, Bool>, tr: Trace<ResultOf<ℕ, ℕ>>(calls), h: run(rest, 3, tr),
) {
    theorem first: run(begin(rest), 0, TAns(1, 1, TAns(2, 3, tr))) {
        by c_start(h)
    }

    theorem stale: run(begin(rest), 0, TAns(0, 2, TAns(2, 3, tr))) {
        by c_start(h)
    }

    theorem no_update: run(begin(rest), 0, TAns(0, 1, TAns(1, 3, tr))) {
        by c_start(h)
    }

    theorem last: run(begin(rest), 0, TAns(0, 1, TAns(2, 2, tr))) {
        by c_start(h)
    }

    theorem missing: run(begin(rest), 0, TAns(0, 1, tr)) {
        by c_start(h)
    }

    theorem extra: run(begin(rest), 0, TAns(0, 1, TAns(2, 3, TAns(3, 4, tr)))) {
        by c_start(h)
    }

    theorem other(alt: Stmt<Bool, Bool>): run(begin(alt), 0, TAns(0, 1, TAns(2, 3, tr))) {
        by c_start(h)
    }
}
"""


SUBRANGE = """import examples::c::tactic::subrange;

namespace C::Store::Pointers({ m, u: Heap }, p: Address, h: Preserves(m, u, offset(p, 8), 24)) {
    theorem before: Preserves(m, u, offset(p, 7), 8) { by c_subrange(h) }
    theorem after: Preserves(m, u, offset(p, 25), 8) { by c_subrange(h) }
    theorem wider: Preserves(m, u, offset(p, 8), 25) { by c_subrange(h) }
    theorem unrelated(q: Address): Preserves(m, u, offset(q, 8), 8) { by c_subrange(h) }
}
"""


ENCLOSING = """import examples::c::tactic::enclosing;

namespace C::Store::Subobject(p: Address, r: Range) {
    theorem before(h: r = Range::mk(offset(p, 16), 16)): Source(r, offset(p, 24), 24, p) {
        by c_enclosing(h)
    }

    theorem outside(h: r = Range::mk(p, 23)): Source(r, offset(p, 24), 24, p) {
        by c_enclosing(h)
    }

    theorem shifted(h: r = Range::mk(p, 128)): Source(r, offset(p, 113), 24, offset(p, 88)) {
        by c_enclosing(h)
    }

    theorem stale(h: r = Range::mk(p, 128)): Source(r, offset(p, 112), 16, offset(p, 88)) {
        by c_enclosing(h)
    }

    theorem other(q: Address, h: r = Range::mk(p, 128)): Source(r, offset(q, 112), 24, offset(q, 88)) {
        by c_enclosing(h)
    }
}
"""


ADJACENT = """import examples::c::tactic::adjacent;
import examples::c::tactic::subprotected;
import std::core::option;

namespace C::Store::Pointers(m: Heap, p: Address, n: ℕ) {
    theorem overlap: Preserves(m, assign(m, offset(offset(p, n), 0), None), offset(offset(p, n), 7), 8) {
        by c_adjacent
    }

    theorem crossed: Preserves(m, assign(m, offset(offset(p, n), 8), None), offset(offset(p, n), 0), 9) {
        by c_adjacent
    }

    theorem same_word: Preserves(m, assign(m, offset(offset(p, n), 8), None), offset(offset(p, n), 8), 8) {
        by c_adjacent
    }
}

namespace C::Source::Links(w: World, p: Store::Address, h: Protected(w, Store::offset(p, 8), 24)) {
    theorem below: Protected(w, Store::offset(p, 7), 8) { by c_subprotected(h) }

    theorem above: Protected(w, Store::offset(p, 25), 8) { by c_subprotected(h) }

    theorem switched(q: Store::Address): Protected(w, Store::offset(q, 8), 8) { by c_subprotected(h) }
}
"""


BLOCKS = """import examples::c::tactic::cells;
import std::core::option;

namespace C::Store::Path::Controls {
    theorem inside: Separate((2, 0), 24, (2, 16), 8) { by c_disjoint }

    theorem byte: Separate((0, 8), 8, (0, 0), 9) { by c_disjoint }

    theorem unknown(x, y: Address): Separate(x, 1, y, 1) { by c_disjoint }

    theorem unresolved(i, j: ℕ): Separate((i, 0), 8, (j, 0), 8) { by c_disjoint }

    theorem overwritten(m: Pointers::Heap, n: u32, p: Pointer):
        Pointers::Holds(Pointers::scalar(Pointers::assign(m, (5, 0), p), (5, 7), 4, n), (5, 0), p) {
        by c_pointer
    }

    theorem scalar(m: Pointers::Heap, n: u32, p: Pointer):
        Pointers::Scalar(Pointers::assign(Pointers::scalar(m, (4, 8), 4, n), (4, 1), p), (4, 8), 4, n) {
        by c_value
    }
}
"""


REGIONS = """import examples::c::tactic::block;
import std::core::bool;
import std::core::option;

namespace C::Store::Path::Controls(s: Space, p: Address) {
    theorem beyond(h: s(p.fst) = Some(Block::mk(4096, true)), at: p.snd = 4089):
        Region(s, p, 8, false) {
        by c_block(4096, h)
    }

    theorem read_only(h: s(p.fst) = Some(Block::mk(4096, false)), at: p.snd = 0):
        Region(s, p, 4096, true) {
        by c_block(4096, h)
    }

    theorem wrapped(n: ℕ, h: s(p.fst) = Some(Block::mk(BitVec::of_nat(n := 64, n), true)),
        low: 2^64 <= n, at: p.snd = 0): Region(s, p, 1, true) {
        by c_block(n, h)
    }

    theorem wrong_block(i: ℕ, h: s(i) = Some(Block::mk(4096, true)), at: p.snd = 0):
        Region(s, p, 8, false) {
        by c_block(4096, h)
    }
}
"""


STORES = """import examples::c::tactic::stores;
import std::data::list::list;
import x86::Thread::Pieces;

namespace C::Object::Effect::Refuse {
    theorem overlap(p: Linear, x: u64, y: u16):
        Same([Put::mk(p, 8, x), Put::mk(p + bv(7, 64), 2, y)],
             [Put::mk(p + bv(7, 64), 2, y), Put::mk(p, 8, x)])
    {
        by c_stores
    }

    theorem wrap(p: Linear, x: u16, y: u8):
        Same([Put::mk(p - bv(1, 64), 2, x), Put::mk(p, 1, y)],
             [Put::mk(p, 1, y), Put::mk(p - bv(1, 64), 2, x)])
    {
        by c_stores
    }

    theorem unknown(p, q: Linear, x, y: u32):
        Same([Put::mk(p, 4, x), Put::mk(q, 4, y)], [Put::mk(q, 4, y), Put::mk(p, 4, x)])
    {
        by c_stores
    }

    theorem replace(p: Linear, x, y: u32): Same([Put::mk(p, 4, x)], [Put::mk(p, 4, y)]) {
        by c_stores
    }
}
"""

SCANS = r"""import examples::c::tactic::scan;
import examples::c::tactic::scan_codes;
import std::core::result;
import std::data::list::list;

namespace C::Source::ByteText::Bad {
    theorem joined: stream.whole(b"ab") = Ok([b"a",b"b"]) {
        by c_scan([(b"a",b""), (b"b",b"")], [])
    }
    theorem decrement: stream.whole(b"--") = Ok([b"-",b"-"]) {
        by c_scan([(b"-",b""), (b"-",b"")], [])
    }
    theorem arrow: stream.whole(b"->") = Ok([b"-",b">"]) {
        by c_scan([(b"-",b""), (b">",b"")], [])
    }
    theorem omitted: stream.whole(b"x;") = Ok([b"x"]) {
        by c_scan([(b"x",b";")], [])
    }
    theorem empty: stream.whole(b"") = Ok([b""]) {
        by c_scan([(b"",b"")], [])
    }
    theorem marker: stream.whole(b"x\n# 2 \"t.c\"\ny") = Ok([b"x",b"#",b"2",b"\"",b"t",b".",b"c",b"\"",b"y"]) {
        by c_scan([(b"x",b"\n"),(b"#",b" "),(b"2",b" "),(b"\"",b""),(b"t",b""),(b".",b""),(b"c",b""),(b"\"",b"\n"),(b"y",b"")], [])
    }
    theorem quote: stream.whole(nul) = Ok([b"'", b"\\", b"0", b"'"]) {
        by c_scan([(b"'",b""),(b"\\",b""),(b"0",b""),(b"'",b"")], [])
    }
    theorem leading: stream.whole(b"x;") = Ok([b";"]) {
        by c_scan([(b";",b"")], b"x")
    }
    theorem text: stream.whole(b"x") = Ok([b"y"]) {
        by c_scan([(b"y",b"")], [])
    }
    theorem spelling: stream.whole(b"x") = Ok([b"y"]) {
        by c_scan([(b"x",b"")], [])
    }
    theorem long_letter: stream.whole(b"a") = Ok([b"a"]) {
        by c_scan_codes([([353],[])], [])
    }
    theorem long_space: stream.whole(b"a ") = Ok([b"a"]) {
        by c_scan_codes([([97],[288])], [])
    }
    theorem wide_token: stream.whole(b"ab") = Ok([b"a",b"b"]) {
        by c_scan_codes([([97],[]),([98],[])], [])
    }
    theorem wide_arrow: stream.whole(b"->") = Ok([b"-",b">"]) {
        by c_scan_codes([([45],[]),([62],[])], [])
    }
    theorem hidden: stream.whole(b"x\n#") = Ok([b"x",b"#"]) {
        by c_scan_codes([([120],[10]),([35],[])], [])
    }
    theorem bytes: stream.whole(b"x") = Ok([b"y"]) {
        by c_scan_codes([([121],[])], [])
    }
    theorem tokens: stream.whole(b"x") = Ok([b"y"]) {
        by c_scan_codes([([120],[])], [])
    }
}
"""


HANDLERS = """import examples::c::tactic::clear_handler;
import std::core::option;
import std::core::result;
import std::data::list::list;

namespace C::Source::Init::Bad {
    fn reset → Handler {
        Handler::mk(b"reset", b"Data", 16, [Member::mk([b"size"], 8, Kind::unsigned(4))])
    }

    fn Seen(text, p, s, field: Text) → Sort {
        ByteText::stream.whole(text) = Ok(reset.signature(p, s, Phrase::tokens(p, field)))
    }

    fn Clears(text: Text) → Sort {
        reset.read(text) = Some([Instruction::mk(Triv, 8, Operand::scalar(4,0))])
    }

    theorem keyword(text: Text, scan: Seen(text,b"if",b"s",b"size")): Clears(text) {
        by c_clear_handler(b"if",b"s",b"size",scan)
    }
    theorem bad_status(text: Text, scan: Seen(text,b"p",b"void",b"size")): Clears(text) {
        by c_clear_handler(b"p",b"void",b"size",scan)
    }
    theorem bad_member(text: Text, scan: Seen(text,b"p",b"s",b"0")): Clears(text) {
        by c_clear_handler(b"p",b"s",b"0",scan)
    }
    theorem duplicate(text: Text, scan: Seen(text,b"p",b"p",b"size")): Clears(text) {
        by c_clear_handler(b"p",b"p",b"size",scan)
    }
    theorem absent(text: Text, scan: Seen(text,b"p",b"s",b"width")): Clears(text) {
        by c_clear_handler(b"p",b"s",b"width",scan)
    }
    theorem wrong_kind(text: Text, scan: Seen(text,b"p",b"s",b"size")):
        reset.read(text) = Some([Instruction::mk(Triv, 8, Operand::null)]) {
        by c_clear_handler(b"p",b"s",b"size",scan)
    }
    theorem wrong_offset(text: Text, scan: Seen(text,b"p",b"s",b"size")):
        reset.read(text) = Some([Instruction::mk(Triv, 0, Operand::scalar(4,0))]) {
        by c_clear_handler(b"p",b"s",b"size",scan)
    }
}
"""


ASSIGNMENTS = """import examples::c::writes::inferred;
import examples::c::tactic::resolve;
import examples::c::tactic::compiled;
import std::core::option;
import std::core::result;
import std::data::list::list;

namespace C::Source::Init::Test {
    fn bad(path: List<Text>, v: Phrase::Value) → List<Phrase::Line> {
        [Phrase::Line::mk(Phrase::Target::mk(b"p", false, b"active", path), v)]
    }

    fn Seen(source: Text, xs: List<Phrase::Line>) → Sort {
        ByteText::stream.whole(source) = Ok(Phrase::text(xs))
    }

    fn Resolved(source: Text, xs: List<Phrase::Line>) → Sort {
        scope.read(source) = Some(scope.lower(xs))
    }

    theorem changed: scope.read(src) = Some(plan) {
        by c_assignments(bad([b"count"], Phrase::Value::update(false)), scanned)
    }
    theorem empty(text: Text, scan: Seen(text, [])): Resolved(text, []) {
        by c_resolve(scan)
    }
    theorem keyword(text: Text, scan: Seen(text, bad([b"int"], Phrase::Value::update(true)))):
        Resolved(text, bad([b"int"], Phrase::Value::update(true))) {
        by c_resolve(scan)
    }
    theorem unknown(text: Text, scan: Seen(text, bad([b"absent"], Phrase::Value::update(false)))):
        Resolved(text, bad([b"absent"], Phrase::Value::update(false))) {
        by c_resolve(scan)
    }
    theorem wrong_type(text: Text, scan: Seen(text, bad([b"count"], Phrase::Value::set(b"done", true)))):
        Resolved(text, bad([b"count"], Phrase::Value::set(b"done", true))) {
        by c_resolve(scan)
    }
    fn ambiguity → Scope<Unit, Unit> { scope with {objects = [object, object]} }
    theorem duplicate_root: ambiguity.read(src) = Some(plan) {
        by c_assignments(lines, scanned)
    }
    theorem no_plan: scope.read(src) = Some([]) {
        by c_assignments(lines, scanned)
    }
    theorem wrong_result(
        s: Store::Space, m: Store::Pointers::Heap, p: Store::Address, cb: Store::Pointer, n: u32,
        g: Store::Region(s, p, 24, true), old: Store::Pointers::Scalar(m, Store::offset(p, 4), 4, n),
    ): env(p, cb).eval(s, m, scope, src) = Some(Store::Writes::apply(m, [])) {
        by c_compiled(checked, by c_writes(g), ⟨by c_reload(old), Triv⟩)
    }
}
"""


def spellings():
    # Feed generated proposals back through Heather, including every
    # two-byte operator, an escaped character literal and trailing gaps.
    pieces = ["import examples::c::tactic::scan;\nimport examples::c::tactic::scan_codes;\n"
              "import std::core::result;\n"
              "import std::data::list::list;\n"]
    for i, text in enumerate((b" \t\n", b"--i->m++; x - -n\r\n", b"p[1]\t= '\\0';",
                              b"++ += -- -> != <= >= == && || << >>", b"a-->b+=_7")):
        hint = spelling.propose(text)
        pieces.append(f"""namespace C::Scan{i} {{
    namespace Expanded {{ fn src → Source::Text {{ {spelling.quote(text)} }} }}
{hint.declarations('src')}
}}
namespace C::Codes{i} {{
    namespace Expanded {{ fn src → Source::Text {{ {spelling.quote(text)} }} }}
{hint.declarations('src', codes=True)}
}}
""")
    for data in (b"x\n# 2 \"f.c\"\n", b"'\x00'", b"'\x01'", b"'X'", b"\xff"):
        try:
            spelling.propose(data)
        except RuntimeError:
            continue
        raise ValueError(f"unexpected proposal for {data!r}")
    return "".join(pieces)


DISPLACEMENTS = """import examples::c::tactic::displacement;
import x86::Thread::Asm;

namespace C::Tactic::Refuse {
    theorem off: Path::target(161, bv(89679, 64)) = 89839 { by c_forward }
    theorem reversed: Path::target(161, bv(12, 64)) = 149 { by c_forward }
    theorem middle: Path::target(147, Asm::back(39)) = 109 { by c_backward }
    theorem before: Path::target(12, Asm::back(2068)) = 2^64 - 2055 { by c_earlier(2055) }
    theorem wrapped: Path::target(12, Asm::back(2068)) = 2^64 - 2055 { by c_earlier(2056) }
}
"""


ROUTES = """import examples::c::tactic::via_tests;
import examples::c::tactic::via;
import examples::c::tactic::site;
import examples::c::tactic::tail_site;
import std::data::list::list;
import x86::Thread::Asm;
import x86::Thread::Calls;
import x86::Thread::Pieces;
import x86::Thread::Path;
import x86::Thread::Program;
import x86::Thread::View::{ View };

namespace C::Object::Routes {
    theorem wrong_jump(own: Rights, v: View):
        Program::Paths(own, v.rip, lines, [2, 0], λ _ => Unit, 0, v)
    {
        λ _ => by c_via(2, by c_forward, (λ _ => Triv, λ _ => Triv))
    }
    theorem missing_right(own: Rights, v: View, write: Need::Met(own, Need::writes(v.down(), 8))):
        Program::Paths(own, v.rip, code, [9], λ _ => Unit, 0, v)
    {
        λ _ => by c_via(9, by c_forward, (write, Triv))
    }
    theorem wrong_op: Reloc::Site(lines, Reloc::Edge::mk(5, 9, 9, 0, 0)) {
        by c_site(bv(4, 64), by c_forward)
    }
    theorem shifted: Reloc::Site(code, Reloc::Edge::mk(6, 10, 10, 0, 0)) {
        by c_site(bv(4, 64), by c_forward)
    }
    theorem changed: Reloc::Site(code, Reloc::Edge::mk(5, 10, 10, 0, 0)) {
        by c_site(bv(5, 64), by c_forward)
    }
    theorem destination: Reloc::Site(code, Reloc::Edge::mk(5, 10, 10, 0, 0)) {
        by c_site(bv(4, 64), by c_forward)
    }
    fn tail → Code {
        [AsmLine::mk(b"\\xe9\\x04\\x00\\x00\\x00", Asm::jmp(bv(4, 64)))]
    }
    theorem call_as_tail: Reloc::TailSite(code, Reloc::Edge::mk(5, 9, 9, 0, 0)) {
        by c_tail_site(bv(4, 64), by c_forward)
    }
    theorem wrong_end: Reloc::TailSite(tail, Reloc::Edge::mk(6, 10, 10, 0, 0)) {
        by c_tail_site(bv(4, 64), by c_forward)
    }
    theorem tail_delta: Reloc::TailSite(tail, Reloc::Edge::mk(5, 10, 10, 0, 0)) {
        by c_tail_site(bv(5, 64), by c_forward)
    }
    theorem tail_target: Reloc::TailSite(tail, Reloc::Edge::mk(5, 10, 10, 0, 0)) {
        by c_tail_site(bv(4, 64), by c_forward)
    }
}
"""


FLAGS = """import examples::c::tactic::flag_tests;
import examples::c::tactic::zero_flag;
import examples::c::object::checkpoint;
import std::data::bitvec::resize;
import std::data::list::list;
import x86::Thread::Calls;
import x86::Thread::Pieces;
import x86::Thread::View::{ View };

namespace C::Object::Gate {
    theorem wrong_operand(x, y: u32): Tactic::ZeroFlag(32, y, beq(x & x, bv(0, 32))) {
        c_test_zero(x)
    }
    theorem full_width(x: u64): Tactic::ZeroFlag(64, x, beq(x.resize(32) & x.resize(32), bv(0, 32))) {
        c_test_zero(x)
    }
    theorem threshold(x: u32): Tactic::ZeroFlag(32, x, beq(x - bv(1, 32), bv(0, 32))) {
        c_compare_zero(x)
    }
    theorem flipped(x: u32, b: Bool, h: Tactic::ZeroFlag(32, x, b), branch: b.not() = true): x = 0 {
        h.skipped(branch)
    }
    theorem stale(x: u32, b, old: Bool, h: Tactic::ZeroFlag(32, x, b), branch: old = true): x = 0 {
        h.zero(branch)
    }
    theorem wrong_pc: Routine::Segment(code, [], 0, [2], start, Routine::Checkpoint(3, flag)) {
        λ _ _ z _ _ => Routine::Checkpoint::mk(Refl(), c_test_zero(input(z)))
    }
    theorem earlier: Routine::Next(code, [], 1, [4, 5], start, flag, exit) { branch }
}
"""


def shifted_pops(tmp):
    # One new error per declaration. All goals refer to the real frame
    # examples, each at the wrong offset or for the wrong register.
    body = ["""import examples::c::tactic::stack_word;
import examples::c::tactic::frames;
import x86::Thread::Calls;
import x86::Thread::View::{ View };

namespace C::Object::Work::FrameExamples {"""]
    tests = []
    for name, frame, offset, reg in [("skipped", "small", 16, "rbx"), ("scratch", "small", 0, "rbx"),
                                     ("shadow_area", "worker", 32, "rbx"), ("wrong_reg", "worker", 48, "rdi"),
                                     ("off_by_byte", "worker", 95, "r15"), ("early", "worker", 96, None),
                                     ("wrong_abi", "small", 56, None)]:
        addr = "z.gpr.rsp" + (f" + bv({offset}, 64)" if offset else "")
        goal = f"Pop(own, z.mem, {addr}, v.gpr.{reg})" if reg else f"CallerWord(own, z.mem, v, {addr})"
        tactic = "c_restore_word" if reg else "c_caller"
        body.append(f"""
    theorem {name}(
        own: Rights, v, z: View, h: Home(own, v, {frame}.spills(v), z.mem), sp: z.gpr.rsp = {frame}.sp(v),
    ): {goal} {{ by {tactic}({frame}, h, sp) }}""")
        tests.append((name, "wrong saved word" if reg else "wrong offset for return address"))
    text = "\n".join(body) + "\n}\n"
    errors = refuses(tmp / "bad_stack.hthr", text, [name for name, _ in tests], marker="c_restore_word")
    for msg, (_, reason) in zip(errors, tests, strict=True):
        if reason not in msg:
            raise ValueError(msg)
    return len(tests)


def interval_errors(tmp):
    """Check the reported byte as well as rejection of the false inclusion."""
    body = """import examples::c::tactic::gap;
import examples::c::tactic::partition;
import std::data::list::list;
import x86::Thread::Pieces;
import x86::Thread::Ranges;

namespace C::Object::Effect::Gaps {
    theorem padding(p: Linear):
        CoveredBytes([Range::mk(p + bv(8, 64), 8), Range::mk(p, 4)], [Range::mk(p, 16)])
    { by c_cover_bytes(p) }

    theorem short(p: Linear):
        CoveredBytes([Range::mk(p + bv(7, 64), 8), Range::mk(p, 8)], [Range::mk(p, 16)])
    { by c_cover_bytes(p) }

    theorem later(p: Linear):
        CoveredBytes([Range::mk(p, 10), Range::mk(p + bv(11, 64), 5)],
            [Range::mk(p, 8), Range::mk(p + bv(8, 64), 8)])
    { by c_cover_bytes(p) }

    theorem repeat(p: Linear):
        CoveredBytes([Range::mk(p, 4), Range::mk(p, 4), Range::mk(p + bv(4, 64), 0)],
            [Range::mk(p, 5)])
    { by c_cover_bytes(p) }

    theorem foreign(p, q: Linear): CoveredBytes([Range::mk(q, 8)], [Range::mk(p, 8)])
    { by c_cover_bytes(p) }

    theorem shifted(p: Linear, n, m: ℕ):
        Partition(p, n + m, [Range::mk(p, n), Range::mk(p + bv(m, 64), m)])
    { by c_partition }

    theorem total(p: Linear, n, m: ℕ):
        Partition(p, n + m + 1, [Range::mk(p, n), Range::mk(p + bv(n, 64), m)])
    { by c_partition }

    theorem not_first(p: Linear):
        CoveredBytes([Range::mk(p, 4), Range::mk(p + bv(8, 64), 8)], [Range::mk(p, 16)]) → Empty
    { by c_gap(p, 5) }

    theorem no_hole(p: Linear):
        CoveredBytes([Range::mk(p, 4), Range::mk(p + bv(4, 64), 4)], [Range::mk(p, 8)]) → Empty
    { by c_gap(p, 4) }
}
"""
    names = ["padding", "short", "later", "repeat", "foreign", "shifted", "total", "not_first", "no_hole"]
    errors = refuses(tmp / "bad_intervals.hthr", body, names, marker="c_cover_bytes")
    for i, offset in enumerate((4, 15, 10, 4)):
        if not errors[i].endswith(f"no grant at offset {offset}"):
            raise ValueError(errors[i])
    if not all("there is no instance" in error for error in errors[4:7]):
        raise ValueError(errors[4:7])
    if not all("expected the first uncovered offset" in error for error in errors[7:]):
        raise ValueError(errors[7:])
    return len(errors)


def exercise(tmp):
    source = tmp / "tactics.hthr"
    source.write_text("import examples::c::queue::insert;\n"
                      "import examples::c::post::loads;\n"
                      "import examples::c::threadpool::broken;\n"
                      "import examples::c::threadpool::guards;\n"
                      "import examples::c::source::scan_tests;\n"
                      "import examples::c::tactic::calculate_tests;\n"
                      "import examples::c::tactic::hex_tests;\n"
                      "import examples::c::tactic::reorder_tests;\n"
                      "import examples::c::tactic::emit_tests;\n"
                      "import examples::c::decode::change_tests;\n"
                      "import examples::c::decode::demo;\n"
                      "import examples::c::decode::sse_tests;\n"
                      "import examples::c::tactic::pick_tests;\n"
                      "import examples::c::record::request_answer;\n"
                      "import examples::c::tactic::select;\n"
                      "import examples::c::tactic::fulfill;\n"
                      "import examples::c::tactic::issue_tests;\n"
                      "import examples::c::tactic::store_bytes_tests;\n"
                      "import examples::c::tactic::cover_bytes_tests;\n"
                      "import examples::c::tactic::gap_tests;\n"
                      "import examples::c::tactic::fuse_tests;\n"
                      "import examples::c::tactic::store_tests;\n"
                      "import examples::c::tactic::displacement_tests;\n"
                      "import examples::c::tactic::immediate_tests;\n"
                      "import examples::c::tactic::via_tests;\n"
                      "import examples::c::tactic::flag_tests;\n"
                      "import examples::c::tactic::stack_word_tests;\n"
                      "import examples::c::writes::alias;\n"
                      "import examples::c::writes::change;\n"
                      "import examples::c::tactic::handler_tests;\n"
                      "import examples::c::tactic::short_tests;\n"
                      "import examples::c::tactic::steps_tests;\n"
                      "import examples::c::tactic::start_tests;\n"
                      "import examples::c::tactic::enclosing_tests;\n"
                      "import examples::c::tactic::adjacent_tests;\n"
                      "import examples::c::tactic::blocks_tests;\n"
                      "import examples::c::tactic::block_tests;\n"
                      "import examples::c::threadpool::iteration;\n"
                      "import examples::c::threadpool::arrival;\n"
                      "import examples::c::threadpool::limited;\n"
                      "import examples::c::threadpool::choose;\n"
                      "import examples::c::control::sequels;\n"
                      "import examples::c::control::universal;\n"
                      + "".join(f"import examples::c::writes::{name};\n"
                              for name in ("client", "tests", "sequence", "touch", "projection", "inferred"))
                      + "".join(f"import examples::c::tactic::{name};\n"
                              for name in ("compound", "callbacks", "tests", "batches", "objects", "fields", "entries",
                                           "bytes", "containers", "widen", "returns", "frames", "outputs", "pointers"))
                      + spellings())
    check(source, wire=source.with_suffix(".k1"), seconds=600, arena_fuel=3_000_000_000)
    blocks = re.findall(r"theorem (\w+)[(:]", BLOCKS)
    regions = re.findall(r"theorem (\w+)\(", REGIONS)
    errors = refuses(tmp / "bad_regions.hthr", REGIONS, regions, marker="c_block")
    hints = ("region extends beyond allocation", "allocation is read-only", "allocation size wraps", "type mismatch")
    for msg, hint in zip(errors, hints, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    errors = refuses(tmp / "bad_blocks.hthr", BLOCKS, blocks, marker="c_disjoint")
    hints = ["source ranges may overlap"] * 4 + ["a later write may break", "a later write may change"]
    for msg, hint in zip(errors, hints, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    names = re.findall(r"theorem (\w+)\(", NEGATIVE)
    refuses(tmp / "tactic_failures.hthr", NEGATIVE, names, "cannot separate byte ranges",
            "there is no instance", "need a full-width write", "a store may modify",
            "a write may overlap", marker="c_apart")
    more = re.findall(r"theorem (\w+)\(", SOURCE)
    refuses(tmp / "bad_objects.hthr", SOURCE, more, "source ranges may overlap",
            "there is no instance", "a later write may break the pointer",
            "a later write may change the scalar", "source fragments may have changed",
            "a write may break the pointer copy", "misaligned field at offset 12",
            "cannot infer field alignment from 4", "alignment must be a power of two 3",
            "field exceeds object at offset 25",
            "Bits::msb(x & x)", "Bits::msb(x & y)", marker="insufficient permission or bytes")
    answers = re.findall(r"theorem (\w+):", WORDS)
    refuses(tmp / "bad_bytes.hthr", WORDS, answers, ".bits.resize(8) == i", ".defined",
            "the goal can be false", "there is no instance", marker="c_byte")
    fields = re.findall(r"theorem (\w+)\(", MEMBERS)
    refuses(tmp / "bad_members.hthr", MEMBERS, fields, "sign extension would narrow the word",
            "unequal offsets from the common base",
            "there is no instance", "displacement misses the enclosing object",
            "displacement misses the selected field", marker="c_sibling")
    updates = re.findall(r"theorem (\w+)[(:]", COMPOUND)
    refuses(tmp / "bad_compound.hthr", COMPOUND, updates, "a write may change the scalar copy",
            "loaded field exceeds the object", "updated field exceeds the object",
            "the pointer may be stale", "a write may have changed the callback",
            "missing or unequal bytes in the scalar field", marker="c_rmw")
    restored = re.findall(r"theorem (\w+)\(", RESTORE)
    refuses(tmp / "bad_returns.hthr", RESTORE, restored, "pop is at the wrong stack offset",
            "stack pointer misses caller's return address", "there is no instance",
            "may overlap a saved register", "may overlap caller's return address", marker="c_pop")
    spans = re.findall(r"theorem (\w+)\(", SPANS)
    refuses(tmp / "bad_spans.hthr", SPANS, spans, "the writes require 112 bytes",
            "the fields end at byte offset 112", "there is no instance", "type mismatch",
            "a later write may break the pointer", "a later write may change the scalar",
            "source fragments may have changed", marker="c_writes")
    traces = re.findall(r"theorem (\w+)\(", TRACES)
    refuses(tmp / "bad_traces.hthr", TRACES, traces, "a field exceeds its writable object",
            "there is no instance", "a write may change the scalar copy", marker="c_trace")
    assignments = re.findall(r"theorem (\w+)\(", INIT)
    refuses(tmp / "bad_init.hthr", INIT, assignments, "unsupported or ill-typed assignments",
            "there is no instance", marker="c_init")
    across = re.findall(r"theorem (\w+)\(", ACROSS)
    refuses(tmp / "bad_across.hthr", ACROSS, across, "first field exceeds the separate range",
            "second field exceeds the separate range", "separation must cover writes through offset 120",
            "there is no instance", "field precedes the preserved range", "unprotected pointer at offset 128",
            "unprotected scalar at offset 32", marker="c_within")
    projection = re.findall(r"theorem (\w+)\(", PROJECTION)
    refuses(tmp / "bad_projection.hthr", PROJECTION, projection, "different store displacement",
            "there is no instance", marker="c_lower")
    activation = re.findall(r"theorem (\w+)\(", ACTIVATION)
    refuses(tmp / "bad_activation.hthr", ACTIVATION, activation, "insufficient caller home space",
            "call violates stack alignment", "return slot may overlap the caller",
            "home area may overlap the caller", marker="c_activation")
    depth_source = (ACTIVATION.replace("tactic::activation", "tactic::extent")
                    .replace("Fits(", "FrameLayout(").replace("c_activation", "c_stack_layout"))
    errors = refuses(tmp / "bad_layout.hthr", depth_source, activation,
                     "insufficient caller home space", "call violates stack alignment",
                     "frame exceeds the address space", marker="c_stack_layout")
    for msg, hint in zip(errors, ("insufficient caller home space", "call violates stack alignment",
                                 "frame exceeds the address space", "frame exceeds the address space"), strict=True):
        if hint not in msg:
            raise ValueError(msg)
    depth = list(activation)
    outputs = re.findall(r"theorem (\w+)\(", OUTPUTS)
    errors = refuses(tmp / "bad_outputs.hthr", OUTPUTS, outputs, "machine store exceeds region",
                     "machine load exceeds region", "machine access exceeds region", marker="a machine store exceeds")
    if not all(message.endswith(("a machine store exceeds its writable region", "a machine store exceeds the proposed ranges",
                                 "cannot cover the store with one grant or matching halves",
                                 "machine store exceeds region",
                                 "machine load exceeds region", "machine access exceeds region")) for message in errors):
        raise ValueError(errors)
    keep = re.findall(r"theorem (\w+)\(", KEEP)
    errors = refuses(tmp / "bad_keep.hthr", KEEP, keep, marker="a written link may alias")
    if not all("a written link may alias" in message for message in errors):
        raise ValueError(errors)
    interact = re.findall(r"theorem (\w+)\(", INTERACT)
    errors = refuses(tmp / "bad_interact.hthr", INTERACT, interact, marker="there is no instance")
    if not all("there is no instance" in message for message in errors):
        raise ValueError(errors)
    iterate = re.findall(r"theorem (\w+)\(", ITERATE)
    errors = refuses(tmp / "bad_loops.hthr", ITERATE, iterate, marker="there is no instance")
    if not all("there is no instance" in message for message in errors):
        raise ValueError(errors)
    then = re.findall(r"theorem (\w+)\(", THEN)
    errors = refuses(tmp / "bad_then.hthr", THEN, then, marker="c_then")
    if not all("proves an equality only when" in message for message in errors):
        raise ValueError(errors)
    safe = re.findall(r"theorem (\w+)\(", SAFE)
    errors = refuses(tmp / "bad_safe.hthr", SAFE, safe, "supply one invariant per loop", marker="c_safe")
    if not all("supply one invariant" in error for error in errors[:2]) or errors[2:] != ["type mismatch"] * 4:
        raise ValueError(errors)
    protocol = re.findall(r"theorem (\w+)[(:]", PROTOCOL)
    errors = refuses(tmp / "bad_protocol.hthr", PROTOCOL, protocol, "supply one state per loop",
                     "a path violates the protocol", marker="there is no instance")
    wanted = ["supply one state per loop"] * 2 + ["a path violates the protocol"] * 4 + ["there is no instance"] * 2
    for msg, hint in zip(errors, wanted, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    cycles = re.findall(r"theorem (\w+)\(", CYCLES)
    errors = refuses(tmp / "bad_cycles.hthr", CYCLES, cycles, marker="there is no instance")
    if not all("there is no instance" in message for message in errors):
        raise ValueError(errors)
    short = re.findall(r"theorem (\w+)\(", SHORT)
    errors = refuses(tmp / "bad_short.hthr", SHORT, short, marker="c_short")
    hints = ("expected equality", "expected equality", "type mismatch", "proves an equality only",
             "type mismatch", "proves an equality only", "type mismatch", "type mismatch")
    for msg, hint in zip(errors, hints, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    steps = re.findall(r"theorem (\w+)\(", STEPS)
    errors = refuses(tmp / "bad_steps.hthr", STEPS, steps, marker="c_steps")
    for name, msg in zip(steps, errors, strict=True):
        hint = "proves an equality only" if name in ("skipped", "breaks", "wrong") else "type mismatch"
        if hint not in msg:
            raise ValueError(msg)
    start = re.findall(r"theorem (\w+)[(:]", START)
    errors = refuses(tmp / "bad_start.hthr", START, start, marker="c_start")
    if not all("there is no instance" in msg and "Prefix::Steps" in msg for msg in errors):
        raise ValueError(errors)
    bounds = re.findall(r"theorem (\w+)[(:]", SUBRANGE)
    errors = refuses(tmp / "bad_subrange.hthr", SUBRANGE, bounds, marker="c_subrange")
    hints = ("subrange begins before", "subrange ends beyond", "subrange ends beyond", "there is no instance")
    for msg, hint in zip(errors, hints, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    enclosing = re.findall(r"theorem (\w+)\(", ENCLOSING)
    errors = refuses(tmp / "bad_enclosing.hthr", ENCLOSING, enclosing, marker="c_enclosing")
    hints = ("container starts before", "member lies beyond", "incorrect offset of the member",
             "incorrect offset of the member", "there is no instance")
    for msg, hint in zip(errors, hints, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    adjacent = re.findall(r"theorem (\w+)[(:]", ADJACENT)
    errors = refuses(tmp / "bad_adjacent.hthr", ADJACENT, adjacent, marker="c_adjacent")
    hints = (["pointer store may overlap"] * 3 +
             ["field starts before", "field ends beyond", "there is no instance"])
    for msg, hint in zip(errors, hints, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    schedule = re.findall(r"theorem (\w+):", LINK_FRAMES)
    errors = refuses(tmp / "bad_frames.hthr", LINK_FRAMES, schedule, marker="required link stores")
    for msg, hint in zip(errors, ("required link stores", "required link stores", "outside the proven"), strict=True):
        if hint not in msg:
            raise ValueError(msg)
    entries = re.findall(r"theorem (\w+)[(:]", ENTRIES)
    errors = refuses(tmp / "bad_entries.hthr", ENTRIES, entries, marker="c_unary")
    outside = "callback slot outside record at offset 16"
    hints = ("wrong direct call target", "wrong stack depth", "expected just the return address on the stack",
             "wrong pointer argument", "live pointer changed", "caller state changed", outside, outside)
    for msg, hint in zip(errors, hints, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    scans = re.findall(r"theorem (\w+):", SCANS)
    errors = refuses(tmp / "bad_scans.hthr", SCANS, scans, marker="c_scan")
    hints = ["check the token boundaries and gaps"] * 7 + [
        "not plain leading whitespace", "different source bytes", "different token list"]
    hints += ["expected byte codes from 0 to 255"] * 2 + ["check the token boundaries and gaps"] * 3
    hints += ["different source bytes", "different token list"]
    for msg, hint in zip(errors, hints, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    handlers = re.findall(r"theorem (\w+)\(", HANDLERS)
    errors = refuses(tmp / "bad_handlers.hthr", HANDLERS, handlers, marker="c_clear_handler")
    hints = ["invalid pointer parameter name", "invalid status parameter name", "invalid member name",
             "callback names must differ"] + ["the member write does not match the claimed plan"] * 3
    for msg, hint in zip(errors, hints, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    changes = re.findall(r"theorem (\w+)[(:]", ASSIGNMENTS)
    errors = refuses(tmp / "bad_assignments.hthr", ASSIGNMENTS, changes, marker="c_compiled")
    hints = (["do not match the token list"] + ["expected a nonempty block"] * 2
             + ["ill-typed or their fields are ambiguous"] * 2
             + ["do not resolve to the claimed instructions"] * 2 + ["there is no instance"])
    for msg, hint in zip(errors, hints, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    count = sum(map(len, (scans, handlers, changes, entries, schedule, interact, iterate, then, safe, protocol, cycles, short, steps,
                          start, bounds, enclosing, adjacent, blocks, keep, outputs, activation, depth, projection, across,
                          assignments, traces, spans, regions,
                          restored, updates, names, more, answers, fields)))
    stores = re.findall(r"theorem (\w+)\(", STORES)
    errors = refuses(tmp / "bad_stores.hthr", STORES, stores, marker="c_stores")
    for msg, hint in zip(errors, ["overlapping bytes"] * 2 + ["there is no instance"] * 2, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    count += len(stores) + assignment_checks.exercise(tmp) + record_checks.exercise(tmp)
    branches = re.findall(r"theorem (\w+):", DISPLACEMENTS)
    errors = refuses(tmp / "bad_displacements.hthr", DISPLACEMENTS, branches, marker="c_forward")
    hints = ["wrong forward destination"] * 2 + ["wrong backward destination", "wrong distance before this symbol",
                                               "wrong wrapped destination"]
    for msg, hint in zip(errors, hints, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    count += len(branches)
    routes = re.findall(r"theorem (\w+)[(:]", ROUTES)
    errors = refuses(tmp / "bad_routes.hthr", ROUTES, routes, "lands(v.rip + bv(9, 64))", marker="c_site")
    hints = (["wrong forward destination", "type mismatch"] + ["wrong call site or displacement"] * 3
             + ["wrong forward destination"] + ["wrong tail jump or displacement"] * 3 + ["wrong forward destination"])
    for msg, hint in zip(errors, hints, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    count += len(routes)
    flags = re.findall(r"theorem (\w+)[(:]", FLAGS)
    errors = refuses(tmp / "bad_flags.hthr", FLAGS, flags, marker="type mismatch")
    hints = ["type mismatch"] * 5 + ["`Refl()` proves an equality", "type mismatch"]
    for msg, hint in zip(errors, hints, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    count += len(flags)
    count += expression_checks.exercise(tmp) + syntax_checks.exercise(tmp) + definition_checks.exercise(tmp)
    count += shifted_pops(tmp) + interval_errors(tmp) + decoder_checks.exercise(tmp) + pick_checks.exercise(tmp)
    count += calculation_checks.exercise(tmp)
    print(f"Rejected {count} false or unsupported proofs", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as temp:
        exercise(Path(temp))
