#[derive(Clone, Copy, PartialEq)]
enum State {
    Start,
    Number,
    AfterPoint,
    Found,
}
use State::*;

/// Lines with `[0-9]+\.[0-9]+` in them, by an automaton that is written out.
pub fn grep_count(xs: &[u8]) -> usize {
    let (mut state, mut count) = (Start, 0);
    for &x in xs {
        state = match (state, x) {
            (Found, b'\n') => {
                count += 1;
                Start
            }
            (Found, _) | (AfterPoint, b'0'..=b'9') => Found,
            (_, b'0'..=b'9') => Number,
            (Number, b'.') => AfterPoint,
            _ => Start,
        };
    }
    count + usize::from(state == Found)
}

#[export_name = "grep_count"]
unsafe extern "C" fn from_c(xs: *const u8, n: usize) -> usize {
    grep_count(std::slice::from_raw_parts(xs, n))
}
