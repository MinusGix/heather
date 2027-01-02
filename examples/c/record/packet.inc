import examples::c::record::transfer;
import examples::c::tactic::named;
import std::data::bitvec::resize;
import std::data::list::list;

namespace C::Source::Records::Comparison {
    fn description(m: DataModel, a: Args) → Named::Fields {
        let k := m.long_bytes();
        [
            (b"p->kind", Named::Change::set(Init::Input::unsigned(4, a.words(b"kind").resize(32)))),
            (b"p->length", Named::Change::set(Init::Input::unsigned(k, a.words(b"length").resize(8 * k)))),
            (b"p->data", Named::Change::set(Init::Input::pointer(b"void", a.pointer(b"data")))),
        ]
    }

    namespace LP64 {
        theorem describes(a: Args): Named::Certified(model, Old::Expanded::file, a, b"p", description(model, a)) {
            by c_named(old.signature_of(declared), loads(a).left)
        }

        theorem reordered(a: Args): Named::Certified(model, New::Expanded::file, a, b"p", description(model, a)) {
            revision.certified(describes(a))
        }
    }

    namespace LLP64 {
        theorem describes(a: Args): Named::Certified(model, Old::Expanded::file, a, b"p", description(model, a)) {
            by c_named(old.signature_of(declared), loads(a).left)
        }

        theorem reordered(a: Args): Named::Certified(model, New::Expanded::file, a, b"p", description(model, a)) {
            revision.certified(describes(a))
        }
    }
}
