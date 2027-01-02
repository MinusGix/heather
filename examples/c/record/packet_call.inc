    theorem before(a: Args, v: View):
        Named::Dispatch(target, Old::Expanded::file, selected, old_file.machine.code.lines,
            a, b"p", description(model, a), v, observed.events(v))
    {
        by c_dispatch(old_file, describes(a), observed.requests(v))
    }

    theorem after(a: Args, v: View):
        Named::Dispatch(target, New::Expanded::file, selected, new_file.machine.code.lines,
            a, b"p", description(model, a), v, observed.events(v))
    {
        by c_dispatch(new_file, reordered(a), observed.requests(v))
    }
