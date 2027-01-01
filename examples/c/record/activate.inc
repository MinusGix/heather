import examples::c::record::activate;
import examples::c::record::transfer;
import examples::c::tactic::named;

namespace C::Source::Records::Comparison::LP64 {
    theorem activate_before: Request::Activates(model, Old::Expanded::file) {
        λ a x => by c_named(old.signature_of(declared), loads(a).left)
    }

    theorem activate_after: Request::Activates(model, New::Expanded::file) {
        λ a x => revision.certified(activate_before(a, x))
    }
}

namespace C::Source::Records::Comparison::LLP64 {
    theorem activate_before: Request::Activates(model, Old::Expanded::file) {
        λ a x => by c_named(old.signature_of(declared), loads(a).left)
    }

    theorem activate_after: Request::Activates(model, New::Expanded::file) {
        λ a x => revision.certified(activate_before(a, x))
    }
}
