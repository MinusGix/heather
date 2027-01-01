    theorem inspect_before(a: Args, x: BitVec(8 * model.long_bytes()), v: View):
        Named::Inspected(old_file, a, b"p", Request::fields(model, a, x), target.first(v), v, observed.events(v))
    {
        by c_inspect(old_file, activate_before(a, x), observed.requests(v))
    }

    theorem inspect_after(a: Args, x: BitVec(8 * model.long_bytes()), v: View):
        Named::Inspected(new_file, a, b"p", Request::fields(model, a, x), target.first(v), v, observed.events(v))
    {
        by c_inspect(new_file, activate_after(a, x), observed.requests(v))
    }
