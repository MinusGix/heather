    theorem before: Request::ByName(target, Old::Expanded::file, selected) {
        λ own v s a m map x rs grant start live init p done =>
            by c_named_call(old_file, activate_before(a, x), start, live, ⟨init, Triv⟩,
                ⟨p, Option::some_inj(done), Triv⟩, p, grant)
    }

    theorem after: Request::ByName(target, New::Expanded::file, selected) {
        λ own v s a m map x rs grant start live init p done =>
            by c_named_call(new_file, activate_after(a, x), start, live, ⟨init, Triv⟩,
                ⟨p, Option::some_inj(done), Triv⟩, p, grant)
    }
