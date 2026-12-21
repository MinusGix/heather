//! Temporary: `compare FILE.k1 [FUEL]` checks each declaration with both
//! evaluators and prints disagreements, totals and the slowest entries.
use k1::wire::Limits;
use std::time::Duration;

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let bytes = std::fs::read(&args[0]).unwrap();
    let fuel = args.get(1).map_or(10_000_000, |n| n.parse().unwrap());
    let (mut n, mut differ, mut total) = (0, 0, [Duration::ZERO; 2]);
    let mut slow = vec![];
    let limits = Limits { nodes: u32::MAX, elements: u32::MAX, offsets: u32::MAX, declarations: u32::MAX, ..Limits::default() };
    let end = k1_arena::compare(&bytes, limits, fuel, |c| {
        n += 1;
        total[0] += c.old.1;
        total[1] += c.lazy.1;
        if c.old.0 != c.lazy.0 {
            differ += 1;
            if differ <= 25 { println!("  #{}: old {:?}, lazy {:?}", c.entry, c.old.0, c.lazy.0); }
        }
        slow.push((c.lazy.1, c.old.1, c.entry));
    });
    println!("{}: {n} declarations, {differ} differ, old {:?}, lazy {:?}{}", args[0], total[0], total[1],
        end.err().map_or(String::new(), |e| format!(", stopped: {e:?}")));
    slow.sort();
    for (new, old, i) in slow.iter().rev().take(5) { println!("  slow #{i}: lazy {new:?}, old {old:?}"); }
}
