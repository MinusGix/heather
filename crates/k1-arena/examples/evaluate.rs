//! Print numbers that the kernel computes: `evaluate FILE.k1 COUNT` prints the last COUNT constants
//! of a wire file from `heather check --wire-out`. Each must be a closed `Nat`. `heather check` can
//! only confirm an answer that is already known. `scripts/rattle-import` uses this to find it.
use k1::{Error, Fuel, Node, nesting, wire};
use k1_arena::Arena;

fn main() { nesting::deep(run) }

fn run() {
    let args: Vec<String> = std::env::args().collect();
    let [_, file, count] = &args[..] else { panic!("usage: evaluate FILE.k1 COUNT") };
    let bytes = std::fs::read(file).expect("the wire file");
    let limits = wire::Limits { fuel: u64::MAX / 4, ..Default::default() };
    let mut db = Arena::from_wire(&bytes, limits, true).expect("a wire file that checks");
    let constant = |i: usize| Node::Const(i as u32, vec![]).expr();
    let (mut low, mut high) = (0, 10_000_000);
    while low < high {
        let middle = (low + high) / 2;
        if matches!(db.evaluate(0, &[], &constant(middle), &mut Fuel::new(1)), Err(Error::Unknown(_))) { high = middle } else { low = middle + 1 }
    }
    for i in low - count.parse::<usize>().expect("a count")..low {
        match db.evaluate(0, &[], &constant(i), &mut Fuel::new(4_000_000_000)) {
            Ok(value) => match &*value {
                Node::Zero => println!("0"),
                Node::NatLit(n) => println!("{n:x}"),
                Node::NatBig(words) => println!("{}", words.iter().rev().map(|w| format!("{w:016x}")).collect::<String>()),
                _ => println!("not a number"),
            },
            Err(error) => println!("{error:?}"),
        }
    }
}
