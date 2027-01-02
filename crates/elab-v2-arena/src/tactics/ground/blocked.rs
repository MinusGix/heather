//! What each stuck call waits for. A search for calls to reopen can skip
//! entire subterms that contain none, even as the branch equations change.
use super::*;
use crate::solve::Arena;

#[derive(Default)]
pub(super) struct Blocked {
    calls: Table<Local>,
    below: Table<bool>,
}

impl Blocked {
    pub(super) fn get(&self, x: &Local) -> Option<&Local> { self.calls.get(x) }

    pub(super) fn clear(&mut self) {
        self.calls.clear();
        self.below.clear();
    }

    /// Whether what the call waits for changed.
    pub(super) fn insert(&mut self, x: Local, on: Local) -> bool {
        if self.get(&x) == Some(&on) { return false }
        // A negative answer for any ancestor of x required a negative
        // answer for every child on the way to x, including x itself.
        // Positive answers depend only on the presence of a call.
        if self.below.get(&x) == Some(&false) { self.below.clear(); }
        self.calls.insert(x, on);
        true
    }

    /// Whether x or any of its subterms is a stuck call.
    pub(super) fn waits_below(&mut self, a: &mut Arena, x: Local) -> Result<bool> {
        if let Some(&waits) = self.below.get(&x) { return Ok(waits) }
        a.tick(0)?;
        let mut path = vec![x];
        'down: while let Some(&x) = path.last() {
            if self.calls.contains_key(&x) { break }
            for y in a.get(x).children() {
                match self.below.get(&y) {
                    Some(true) => break 'down,
                    Some(false) => {}
                    None => {
                        a.tick(0)?;
                        path.push(y);
                        continue 'down
                    }
                }
            }
            self.below.insert(x, false);
            path.pop();
        }
        for &x in &path { self.below.insert(x, true); }
        Ok(!path.is_empty())
    }
}

#[test]
fn a_new_stuck_call_can_be_under_several_cached_terms() {
    let mut a = Arena::default();
    a.reset();
    a.levels.raise(10_000);
    let x = a.put(N::Var(0)).unwrap();
    let y = a.put(N::Succ(x)).unwrap();
    let pair = a.put(N::App(y, y)).unwrap();
    let other = a.put(N::App(y, x)).unwrap();
    let mut blocked = Blocked::default();
    assert!(!blocked.waits_below(&mut a, pair).unwrap());
    assert!(!blocked.waits_below(&mut a, other).unwrap());
    assert!(blocked.insert(x, y));
    assert!(blocked.waits_below(&mut a, pair).unwrap());
    assert!(blocked.waits_below(&mut a, other).unwrap());
    assert!(!blocked.insert(x, y));
    assert!(blocked.insert(x, other));
    assert_eq!(blocked.get(&x), Some(&other));
    assert!(blocked.waits_below(&mut a, y).unwrap());
    blocked.clear();
    assert!(!blocked.waits_below(&mut a, pair).unwrap());
    assert!(!blocked.waits_below(&mut a, other).unwrap());
}
