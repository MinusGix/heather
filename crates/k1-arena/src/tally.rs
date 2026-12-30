//! Which definitions checking opens, and what that costs. Nothing is counted
//! until [start], and then only on that thread.
//!
//! The steps from opening one definition to opening the next count for the
//! first, and so does the time. Those after it has returned are its as well,
//! until something else is opened. So the counts say where the work is, not who
//! asked for it. Steps are the same in every run, but some are far quicker than
//! others: choosing among forty cases takes forty, in a few nanoseconds each.
use k1::hash::HashMap;
use std::{cell::RefCell, time::Instant};

thread_local! { static FOUND: RefCell<Option<Found>> = const { RefCell::new(None) } }

#[derive(Default)]
pub struct Found {
    /// All steps, with those before anything was opened.
    pub steps: u64,
    pub opened: HashMap<u32, Cost>,
}
/// How often a definition was opened, the steps, and the time in nanoseconds.
#[derive(Clone, Copy, Debug, Default)]
pub struct Cost { pub times: u64, pub steps: u64, pub time: u64 }
pub fn start() { FOUND.set(Some(Found::default())) }
pub fn stop() { FOUND.set(None) }
pub(crate) fn active() -> bool { FOUND.with_borrow(Option::is_some) }
/// What was found since [start] or the last call. None if not started.
pub fn take() -> Option<Found> { FOUND.with_borrow_mut(|found| found.as_mut().map(std::mem::take)) }

/// The count of one transaction.
pub(crate) struct Count { last: Option<u32>, fuel: u64, since: Instant, opened: HashMap<u32, Cost> }
impl Count {
    pub fn new(fuel: u64) -> Option<Box<Self>> {
        FOUND.with_borrow(Option::is_some).then(|| Box::new(Self { last: None, fuel, since: Instant::now(), opened: HashMap::default() }))
    }
    /// Charge what was spent since the last call. `fuel` is what is left.
    pub fn settle(&mut self, fuel: u64) {
        let spent = self.fuel.saturating_sub(fuel);
        self.fuel = fuel;
        let since = std::mem::replace(&mut self.since, Instant::now());
        if let Some(last) = self.last {
            let cost = self.opened.entry(last).or_default();
            cost.steps += spent;
            cost.time += (self.since - since).as_nanos() as u64;
        }
    }
    /// Go on with another supply of fuel, after [Self::settle].
    pub fn refill(&mut self, fuel: u64) { self.fuel = fuel }
    #[cold]
    pub fn open(&mut self, id: u32, fuel: u64) {
        self.settle(fuel);
        self.last = Some(id);
        self.opened.entry(id).or_default().times += 1;
    }
    pub fn finish(self, steps: u64) {
        FOUND.with_borrow_mut(|found| if let Some(found) = found {
            found.steps += steps;
            for (id, n) in self.opened {
                let all = found.opened.entry(id).or_default();
                *all = Cost { times: all.times + n.times, steps: all.steps + n.steps, time: all.time + n.time };
            }
        });
    }
}
