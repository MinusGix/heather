import examples::c::tactic::source_result;
import std::data::bitvec::ring;

namespace C::Source::Records::Comparison::LP64 {
    theorem count(a: Args, x: BitVec(8 * model.long_bytes()), s: Store::Space, m: Store::Pointers::Heap,
        live: Named::Writable(model, Old::Expanded::file, a, s, b"p"),
        known: Member(model, Old::Expanded::file, a, m, b"p->active.count", Init::Input::unsigned(model.long_bytes(), x))):
        Member(model, Old::Expanded::file, a, Inferred::old_result(a, x, s, m, live, ⟨known, Triv⟩).out,
            b"p->active.count", Init::Input::unsigned(model.long_bytes(), x + 1))
    {
        by c_result(Inferred::old_result(a, x, s, m, live, ⟨known, Triv⟩))
    }
}

namespace C::Source::Records::Comparison::LLP64 {
    theorem count(a: Args, x: BitVec(8 * model.long_bytes()), s: Store::Space, m: Store::Pointers::Heap,
        live: Named::Writable(model, Old::Expanded::file, a, s, b"p"),
        known: Member(model, Old::Expanded::file, a, m, b"p->active.count", Init::Input::unsigned(model.long_bytes(), x))):
        Member(model, Old::Expanded::file, a, Inferred::old_result(a, x, s, m, live, ⟨known, Triv⟩).out,
            b"p->active.count", Init::Input::unsigned(model.long_bytes(), x + 1))
    {
        by c_result(Inferred::old_result(a, x, s, m, live, ⟨known, Triv⟩))
    }
}
