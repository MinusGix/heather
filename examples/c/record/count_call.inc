    theorem count_at_return(a: Args, x: BitVec(8 * model.long_bytes()), s: Store::Space,
        map: Object::Transfer::Layout(s), v: View, own: Rights, m: Store::Pointers::Heap,
        args: Call::Input::Arguments(map, interface, a, target, v),
        start: Named::Ready(target, Old::Expanded::file, selected, map.at(a.base(b"p")),
            Inferred::fields(a, x), s, m, map, own, v),
        live: Named::Writable(model, Old::Expanded::file, a, s, b"p"),
        known: Member(model, Old::Expanded::file, a, m, b"p->active.count", Init::Input::unsigned(model.long_bytes(), x))):
        Eventually(own, Named::ReadBack(target, Old::Expanded::file, a, b"p", Inferred::fields(a, x), s, m, map, v,
            b"p->active.count", Init::Input::unsigned(model.long_bytes(), x + 1)), v)
    {
        have call := InferredCall::old_call(a, x, v, s, map, interface, old.signature_of(declared), args);
        by c_read_return(call.returns(own, m, start, live, ⟨known, Triv⟩))
    }
