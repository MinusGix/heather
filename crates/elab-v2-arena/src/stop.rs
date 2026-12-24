//! Ending an elaboration early, for an editor whose text has changed.
//!
//! A stopped elaboration fails like one that ran out of steps, and every path
//! that handles this handles that too. So whoever can ask for it has to look at
//! `asked` before the result. The kernels don't know about it: a call to one
//! runs to its end, within its own limit.
use std::{sync::{Arc, atomic::{AtomicBool, Ordering}}, time::Instant};

#[derive(Clone, Default)]
pub struct Stop {
    pub flag: Arc<AtomicBool>,
    pub deadline: Option<Instant>,
}

impl Stop {
    pub fn asked(&self) -> bool {
        self.flag.load(Ordering::Relaxed) || self.deadline.is_some_and(|d| Instant::now() >= d)
    }
}
