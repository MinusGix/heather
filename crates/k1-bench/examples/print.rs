//! Have the kernel work out a number, and write its bytes, the highest first.
//! Text and machine code can be put into one number this way: start with 1, and
//! for each byte multiply by 256 and add it. The 1 is written too, as the first
//! byte, so that zeros after it aren't lost.
//!
//!   print <root> <cache> <file.hthr> <name>[,<name>…] [out]
//!
//! The modules are checked before. So the theorems come without their proofs here.
//!
//! With several names, `out` is a folder that gets a file for each of them.
use heather_k1::{Fuel, Node, wire};
use k1_arena::Arena;
use heather_k1_bench::library::{LIMITS, files, statements};
use std::{fs, io::Write, path::Path, time::Instant};

fn main() { heather_k1::nesting::deep(run) }

fn run() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [root, cache, file, name, out @ ..] = &args[..] else { panic!("print <root> <cache> <file.hthr> <name>[,<name>…] [out]") };
    let files = files::discover(file.as_ref(), Some(Path::new(root)), fs::read_to_string(file).unwrap()).unwrap();
    let built = heather_k1_modules::build_files(Path::new(cache), &files).unwrap_or_else(|e| panic!("{e}"));
    let linked = built.link(files.iter().map(|f| f.name.as_str())).unwrap();
    let limits = wire::Limits { nodes: 16_000_000, elements: 32_000_000, offsets: 16_000_000, ..LIMITS };
    let mut kernel = Arena::from_wire(&statements(&linked.decls), limits, true).unwrap();
    let names: Vec<&str> = name.split(',').collect();
    for name in &names {
        let symbol = built.resolve(&files.last().unwrap().name, name).unwrap().expect("no such name");
        let id = linked.symbols.iter().position(|s| *s == symbol).unwrap() as u32;
        let (start, mut fuel) = (Instant::now(), Fuel::new(u64::MAX / 4));
        let before = fuel.remaining();
        let value = kernel.evaluate(0, &[], &Node::Const(id, vec![]).expr(), &mut fuel).unwrap();
        eprintln!("{name}: {} steps, {:.1?}", before - fuel.remaining(), start.elapsed());
        let words = match &*value { &Node::NatLit(n) => vec![n], Node::NatBig(ws) => ws.clone(), Node::Zero => vec![], other => {
            // The names say where it is stuck: at a theorem, whose proof isn't here, or at a value that isn't known.
            let text = format!("{other:?}");
            let names: Vec<&str> = text.split("Const(").skip(1).filter_map(|s| linked.symbols.get(s.split(',').next()?.parse::<usize>().ok()?)).map(|s| s.text()).collect();
            panic!("not a number: {} … {}", names[..names.len().min(30)].join(" "), names[names.len().saturating_sub(30)..].join(" "))
        } };
        let mut bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        while bytes.last() == Some(&0) { bytes.pop(); }
        bytes.reverse();
        match out {
            [path] if names.len() > 1 => fs::write(Path::new(path).join(name), bytes).unwrap(),
            [path] => fs::write(path, bytes).unwrap(),
            _ => std::io::stdout().write_all(&bytes).unwrap(),
        }
    }
}
