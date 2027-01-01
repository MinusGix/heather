import examples::c::record::request_fields;
import examples::c::tactic::contract;

namespace C::Source::Records::Comparison {
    theorem linux: Request::Specification(LP64::model, Old::Expanded::file)
        ∧ Request::Specification(LP64::model, New::Expanded::file)
    {
        ⟨λ a x => by c_contract(LP64::loads(a).left), λ a x => by c_contract(LP64::loads(a).right)⟩
    }

    theorem windows: Request::Specification(LLP64::model, Old::Expanded::file)
        ∧ Request::Specification(LLP64::model, New::Expanded::file)
    {
        ⟨λ a x => by c_contract(LLP64::loads(a).left), λ a x => by c_contract(LLP64::loads(a).right)⟩
    }
}
