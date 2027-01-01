import examples::c::record::activate;
import examples::c::tactic::field_cover;
import std::data::list::list;
import x86::Thread::Pieces;
import x86::Thread::Ranges;

namespace C::Source::Records::Comparison {
    namespace LP64 {
        theorem old_prefix(a: Args, x: BitVec(8 * model.long_bytes()), p: Linear):
            Named::Includes(model, Old::Expanded::file, b"p", p,
                Request::fields(model, a, x), [Range::mk(p, 16)]) → Empty
        {
            by c_field_gap(old.signature_of(declared), 4)
        }

        theorem new_prefix(a: Args, x: BitVec(8 * model.long_bytes()), p: Linear):
            Named::Includes(model, New::Expanded::file, b"p", p,
                Request::fields(model, a, x), [Range::mk(p, 16)]) → Empty
        {
            by c_field_gap(new.signature_of(declared), 4)
        }
    }

    namespace LLP64 {
        theorem old_prefix(a: Args, x: BitVec(8 * model.long_bytes()), p: Linear):
            Named::Includes(model, Old::Expanded::file, b"p", p,
                Request::fields(model, a, x), [Range::mk(p, 8)])
        {
            by c_field_cover(old.signature_of(declared))
        }

        theorem new_prefix(a: Args, x: BitVec(8 * model.long_bytes()), p: Linear):
            Named::Includes(model, New::Expanded::file, b"p", p,
                Request::fields(model, a, x), [Range::mk(p, 8)])
        {
            by c_field_cover(new.signature_of(declared))
        }
    }
}
