    theorem before: Request::Returns(target, Old::Expanded::file, selected) {
        λ own v s a m map x start live init p done =>
            Request::deliver(p, done, by c_fulfill(old_file, by c_contract(loads(a).left), start, live, ⟨init, Triv⟩,
                ⟨p, Option::some_inj(done), Triv⟩))
    }

    theorem after: Request::Returns(target, New::Expanded::file, selected) {
        λ own v s a m map x start live init p done =>
            Request::deliver(p, done, by c_fulfill(new_file, by c_contract(loads(a).right), start, live, ⟨init, Triv⟩,
                ⟨p, Option::some_inj(done), Triv⟩))
    }
