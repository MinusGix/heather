    theorem before(a: Args, x: BitVec(8 * model.long_bytes()), v: View):
        Named::Dispatch(target, Old::Expanded::file, selected, old_file.machine.code.lines,
            a, b"p", Request::fields(model, a, x), v, observed.events(v))
    {
        by c_dispatch(old_file, activate_before(a, x), observed.requests(v))
    }

    theorem after(a: Args, x: BitVec(8 * model.long_bytes()), v: View):
        Named::Dispatch(target, New::Expanded::file, selected, new_file.machine.code.lines,
            a, b"p", Request::fields(model, a, x), v, observed.events(v))
    {
        by c_dispatch(new_file, activate_after(a, x), observed.requests(v))
    }
