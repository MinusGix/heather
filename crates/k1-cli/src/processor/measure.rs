//! Runs the loops of profiles/loops.txt on this processor. `heather` writes the program for that itself, so it needs no compiler.
use super::super::run;
use std::collections::BTreeMap;

const LOOPS: &str = include_str!("../../../../profiles/loops.txt");
/// driver.s in bytes, after the places of its parts.
const DRIVER: &str = include_str!("driver.hex");

/// Where things are in memory, as driver.s has them.
const CODE: u64 = 0x40_0000;
const TABLE: u64 = 0x800_0000;
const BUFFER: u64 = 0x1f00_0000;
const RING: u64 = 0x2000_0000;
const END: u64 = 0x3000_0000;
/// So many cycles have the additions that each row begins with.
const ADDITIONS: f64 = 16384.0;

/// A line of loops.txt: so many times in a round.
struct Line { name: &'static str, times: u64, bytes: Vec<u8> }

fn hex(text: &str) -> Vec<u8> {
    let digits: Vec<_> = text.chars().filter_map(|c| c.to_digit(16)).collect();
    digits.as_chunks::<2>().0.iter().map(|[a, b]| (a * 16 + b) as u8).collect()
}

/// All but the last part, which is about data and not about one property.
fn lines() -> impl Iterator<Item = Line> {
    let loops = LOOPS.split("\n## jumps").next().unwrap_or_default();
    loops.lines().filter(|l| !l.starts_with('#')).filter_map(|line| {
        let [name, times, _, bytes] = line.split('|').map(str::trim).collect::<Vec<_>>().try_into().ok()?;
        Some(Line { name, times: times.parse().ok()?, bytes: hex(bytes) })
    })
}

/// The caches for data, from the smallest on: bytes, and how many places there are for a line.
pub struct Cache { pub bytes: u64, pub ways: u64 }

pub fn caches() -> Vec<Cache> {
    let mut found: Vec<_> = (0..8).filter_map(|i| {
        let read = |name: &str| std::fs::read_to_string(format!("/sys/devices/system/cpu/cpu0/cache/index{i}/{name}")).ok();
        if read("type")?.trim() == "Instruction" { return None }
        let size = read("size")?;
        let (number, unit) = size.trim().split_at(size.trim().find(|c: char| !c.is_ascii_digit())?);
        let bytes = number.parse::<u64>().ok()? << if unit == "M" { 20 } else { 10 };
        Some(Cache { bytes, ways: read("ways_of_associativity")?.trim().parse().ok()? })
    }).collect();
    found.sort_by_key(|c| c.bytes);
    found
}

/// The program, a row at a time.
struct Program { code: Vec<u8>, rows: Vec<[u64; 3]>, names: Vec<Option<(String, f64)>> }

impl Program {
    /// So many rounds of a function. The time counts under this name, for so many things in all.
    fn row(&mut self, function: u64, rounds: u64, at: u64, counts: Option<(&str, u64)>) {
        self.rows.push([CODE + function, rounds, at]);
        self.names.push(counts.map(|(name, times)| (name.to_owned(), (rounds * times) as f64)));
    }
    /// An executable for Linux: the code, and memory that begins with the table.
    fn file(&self) -> Vec<u8> {
        const HEADERS: usize = 64 + 2 * 56;
        const PAGE: usize = 4096;
        let table: Vec<u8> = self.rows.iter().flatten().chain(&[0; 3]).flat_map(|w| w.to_le_bytes()).collect();
        let (first, second) = (PAGE, (PAGE + self.code.len()).next_multiple_of(PAGE));
        let mut out = b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0".to_vec();
        out.extend([2u16, 62].iter().flat_map(|h| h.to_le_bytes()));
        out.extend(1u32.to_le_bytes());
        out.extend([CODE, 64, 0].iter().flat_map(|w| w.to_le_bytes()));
        out.extend(0u32.to_le_bytes());
        out.extend([64u16, 56, 2, 0, 0, 0].iter().flat_map(|h| h.to_le_bytes()));
        for (rights, at, start, bytes, room) in [(5u32, first, CODE, self.code.len(), self.code.len() as u64), (6, second, TABLE, table.len(), END - TABLE)] {
            out.extend([1u32, rights].iter().flat_map(|w| w.to_le_bytes()));
            out.extend([at as u64, start, start, bytes as u64, room, PAGE as u64].iter().flat_map(|w| w.to_le_bytes()));
        }
        debug_assert_eq!(out.len(), HEADERS);
        out.resize(first, 0);
        out.extend(&self.code);
        out.resize(second, 0);
        out.extend(table);
        out
    }
}

/// Cycles for each loop, once, and in how many of the loops the runs differ by more than a tenth.
pub struct Measured { pub cycles: BTreeMap<String, f64>, pub restless: usize }

/// Another program on the same core can disturb everything for a while. So there are many short passes with pauses between
/// them. It only makes a loop slower, so of all runs one of the fastest counts.
pub fn measure(passes: usize, caches: &[Cache]) -> Result<Measured, String> {
    let mut all: BTreeMap<String, Vec<f64>> = BTreeMap::new();
    for pass in 0..passes {
        if pass > 0 { std::thread::sleep(std::time::Duration::from_millis(100)) }
        for (name, cycles) in once(8, caches)? { all.entry(name).or_default().extend(cycles) }
    }
    let mut restless = 0;
    let cycles = all.into_iter().map(|(name, mut cycles)| {
        cycles.sort_by(f64::total_cmp);
        let (one, middle) = (cycles[cycles.len() / 20], cycles[cycles.len() / 2]);
        restless += usize::from(middle > 1.1 * one);
        (name, one)
    }).collect();
    Ok(Measured { cycles, restless })
}

fn once(bursts: usize, caches: &[Cache]) -> Result<BTreeMap<String, Vec<f64>>, String> {
    let (places, code) = DRIVER.split_once("\n\n").ok_or("driver.hex has no places")?;
    let place = |name: &str| places.lines().find_map(|l| u64::from_str_radix(l.strip_prefix(name)?.strip_prefix(' ')?, 16).ok()).ok_or(format!("driver.hex has no {name}"));
    let [ring, walk, easy, hard, before, behind] = [place("ring")?, place("walk")?, place("easy")?, place("hard")?, place("before")?, place("behind")?];
    let mut program = Program { code: hex(code), rows: vec![], names: vec![] };
    let start = program.code[before as usize..behind as usize].to_vec();
    let mut loops = Vec::new();
    for line in lines() {
        let code = &mut program.code;
        // The round begins at a line of 64 bytes, and what comes before it does nothing.
        code.resize((code.len() + start.len()).next_multiple_of(64) - start.len(), 0x90);
        let function = code.len() as u64;
        code.extend(&start);
        let round = code.len();
        for _ in 0..line.times { code.extend(&line.bytes) }
        code.extend([0x48, 0xff, 0xcb, 0x0f, 0x85]); // dec rbx, jnz
        let back = round as i32 - (code.len() as i32 + 4);
        code.extend(back.to_le_bytes());
        code.push(0xc3);
        loops.push((line.name, function, line.times));
    }
    for burst in 0..=bursts {
        // The first of each is to get warm.
        let counts = |name, times| (burst > 0).then_some((name, times));
        // Each has a buffer of its own, since some need zeros and others write.
        for (i, &(name, function, times)) in (0..).zip(&loops) {
            let rounds = if name.starts_with("copy 1") || name.starts_with("copy 2") { 64 } else if times < 8 { 16384 } else { 1024 };
            program.row(function, rounds, BUFFER + (i << 16), counts(name, times))
        }
        program.row(easy, 1024, BUFFER, counts("a jump that is easy", 8));
        program.row(hard, 1024, BUFFER, counts("a jump that nobody can guess", 8));
    }
    // Half of the first two caches, and of the third no more than what is likely to be ours alone.
    let sizes = caches.iter().zip([2, 2, 4]).map(|(c, part)| c.bytes / part).chain([END - RING]).zip(["the first cache", "the second cache", "the third cache", "memory"]);
    for (bytes, name) in sizes {
        let lines = (bytes.min(if name == "the third cache" { 8 << 20 } else { END - RING }) / 64).next_power_of_two().min((END - RING) / 64);
        program.row(ring, lines, RING, None);
        if name != "memory" { program.row(walk, lines.div_ceil(32), RING, None) }
        for _ in 0..bursts { program.row(walk, 64, RING, Some((name, 32))) }
    }
    let said = run::start::output(&program.file())?;
    let ticks: Vec<_> = said.as_chunks::<16>().0.iter().map(|b| { let (a, c) = b.split_at(8); [a, c].map(|x| u64::from_le_bytes(x.try_into().unwrap_or_default()) as f64) }).collect();
    if ticks.len() != program.rows.len() { return Err(format!("the program has {} rows and answered {}", program.rows.len(), ticks.len())) }
    // Additions that were disturbed would make a loop look fast.
    let mut additions: Vec<_> = ticks.iter().map(|t| t[0]).collect();
    additions.sort_by(f64::total_cmp);
    let usual = additions[additions.len() / 4];
    // On a busy machine that can be so each time. Then the one that was disturbed least counts.
    let mut looks: BTreeMap<String, Vec<(f64, f64)>> = BTreeMap::new();
    for ([additions, took], name) in ticks.into_iter().zip(program.names) {
        if let Some((name, things)) = name { looks.entry(name).or_default().push((additions, took / additions * ADDITIONS / things)) }
    }
    Ok(looks.into_iter().map(|(name, looks)| {
        let least = looks.iter().map(|look| look.0).fold(f64::INFINITY, f64::min);
        (name, looks.into_iter().filter(|look| look.0 <= least.max(1.02 * usual)).map(|look| look.1).collect())
    }).collect())
}
