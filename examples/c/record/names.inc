import examples::c::record::request_names;
import examples::c::tactic::select;

namespace C::Source::Records::Comparison::LP64 {
    theorem names_before: Request::Selects(model, Old::Expanded::file) {
        λ a x => by c_fields(old.signature_of(declared))
    }

    theorem names_after: Request::Selects(model, New::Expanded::file) {
        λ a x => by c_fields(new.signature_of(declared))
    }
}

namespace C::Source::Records::Comparison::LLP64 {
    theorem names_before: Request::Selects(model, Old::Expanded::file) {
        λ a x => by c_fields(old.signature_of(declared))
    }

    theorem names_after: Request::Selects(model, New::Expanded::file) {
        λ a x => by c_fields(new.signature_of(declared))
    }
}
