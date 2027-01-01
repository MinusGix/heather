    theorem read_before: Request::Ensures(target, selected, Request::Answer(target, Old::Expanded::file)) {
        Request::answer(names_before, before)
    }

    theorem read_after: Request::Ensures(target, selected, Request::Answer(target, New::Expanded::file)) {
        Request::answer(names_after, after)
    }
