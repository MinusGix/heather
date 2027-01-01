//! What a processor takes for each thing, as a file that one can read: `profiles/golden_cove.toml` and others like it.
//!
//! A measured profile begins as the one of a processor like it, since some numbers can't be measured with a few loops. Each rule
//! below takes one number from one loop.
use std::collections::BTreeMap;

const KNOWN: [(&str, &str); 2] = [("golden_cove", include_str!("../../../../profiles/golden_cove.toml")), ("zen3", include_str!("../../../../profiles/zen3.toml"))];
/// The one that is taken if nobody says anything.
pub const USUAL: &str = "golden_cove";

/// The lines of the file, so that its remarks stay.
#[derive(Clone)]
pub struct Profile { lines: Vec<String> }

impl Profile {
    /// One that comes with Heather, by its name, or a file.
    pub fn named(name: &str) -> Result<Self, String> {
        let text = match KNOWN.iter().find(|k| k.0 == name) {
            Some((_, text)) => (*text).to_owned(),
            None => std::fs::read_to_string(name).map_err(|e| format!("{name}: {e}\nThe profiles that come with Heather are {}", KNOWN.map(|k| k.0).join(" and ")))?,
        };
        let it = Self { lines: text.lines().map(str::to_owned).collect() };
        if it.get("processor", "width").is_none() { return Err(format!("{name}: this is no profile of a processor")) }
        Ok(it)
    }
    /// One from the same maker as this processor.
    pub fn like(maker: &str) -> &'static str { if maker == "AuthenticAMD" { "zen3" } else { USUAL } }

    fn at(&self, table: &str, key: &str) -> Option<usize> {
        let head = self.lines.iter().position(|l| l.strip_prefix('[').and_then(|l| l.split(']').next()) == Some(table))?;
        let own = self.lines[head + 1..].iter().take_while(|l| !l.starts_with('['));
        own.clone().position(|l| l.split_once('=').is_some_and(|(k, _)| k.trim() == key)).map(|i| head + 1 + i)
    }
    /// The value as it stands there, without the remark behind it.
    pub fn get(&self, table: &str, key: &str) -> Option<&str> { Some(self.lines[self.at(table, key)?].split_once('=')?.1.split('#').next()?.trim()) }
    /// The remark goes, since it was about the old value.
    fn set(&mut self, table: &str, key: &str, value: &str) {
        if let Some(i) = self.at(table, key) && self.get(table, key) != Some(value) { self.lines[i] = format!("{key} = {value}") }
    }
    pub fn number(&self, table: &str, key: &str) -> u64 { self.get(table, key).and_then(|v| v.parse().ok()).unwrap_or(0) }
    fn put(&mut self, key: &str, value: f64) { self.set("processor", key, &(value.round().max(0.0) as u64).to_string()) }

    fn list(&self, table: &str, key: &str) -> Vec<String> {
        self.get(table, key).map_or(vec![], |v| v.trim_matches(['[', ']']).split(',').map(|p| p.trim().to_owned()).filter(|p| !p.is_empty()).collect())
    }
    /// The places of a kind of unit.
    fn places(&self, unit: &str) -> Vec<u32> { self.list("units", unit).iter().filter_map(|p| p.parse().ok()).collect() }
    pub fn count(&self, unit: &str) -> usize { self.places(unit).len() }
    /// So many places for this unit. Those that it had stay, as far as they are among `from`, and new ones come from there.
    fn units(&mut self, unit: &str, count: usize, from: Option<&str>) {
        let old = self.places(unit);
        let others: Vec<u32> = match from {
            Some(from) => self.places(from),
            // Places that nothing else has.
            None => { let all = ["alu", "jump", "load", "store_address", "store_data", "vector", "move"].map(|u| self.places(u)).concat(); (0..32).filter(|p| !all.contains(p)).collect() }
        };
        let mut new: Vec<u32> = old.iter().copied().filter(|p| from.is_none() || others.contains(p) || !self.places("alu").contains(p) && unit.starts_with("jump")).collect();
        new.truncate(count);
        for p in others { if new.len() < count && !new.contains(&p) { new.push(p) } }
        self.set("units", unit, &format!("{new:?}"));
    }
    fn latency(&self, name: &str) -> f64 { self.list("instructions", name).get(1).and_then(|n| n.parse().ok()).unwrap_or(1.0) }
    /// How long these instructions take.
    fn takes(&mut self, names: &[&str], cycles: f64) {
        for name in names {
            let mut parts = self.list("instructions", name);
            let cycles = cycles.round().max(1.0) as u64;
            if let Some(takes) = parts.get_mut(1) { *takes = cycles.to_string() }
            // No unit is busy for longer than that.
            if let Some(busy) = parts.get_mut(2) && busy.parse::<u64>().is_ok_and(|b| b > cycles) { *busy = cycles.to_string() }
            self.set("instructions", name, &format!("[{}]", parts.join(", ")));
        }
    }
    /// Which units do these instructions.
    fn done_by(&mut self, names: &[&str], unit: &str) {
        for name in names {
            let mut parts = self.list("instructions", name);
            if let Some(first) = parts.first_mut() { *first = format!("\"{unit}\"") }
            self.set("instructions", name, &format!("[{}]", parts.join(", ")));
        }
    }

    /// What the loops took, in cycles for one line each.
    pub fn fit(&mut self, cycles: &BTreeMap<String, f64>, caches: &[super::measure::Cache]) -> Result<(), String> {
        let took = |name: &str| cycles.get(name).copied().ok_or_else(|| format!("no loop is called `{name}`"));
        // So many of six things in a cycle.
        let six = |name: &str| took(name).map(|c| (6.0 / c).round().max(1.0) as usize);

        self.put("width", 1.0 / took("nop")?);
        for (cache, [size, ways]) in caches.iter().zip([["l1", "l1_ways"], ["l2", "l2_ways"], ["l3", "l3_ways"]]) {
            // A large third cache is there for many programs at once.
            self.put(size, cache.bytes.min(32 << 20) as f64);
            self.put(ways, cache.ways as f64);
        }
        for (key, name) in [("l1_takes", "the first cache"), ("l2_takes", "the second cache"), ("l3_takes", "the third cache"), ("memory_takes", "memory")] { self.put(key, took(name)?) }
        // Half of the jumps that nobody can guess are guessed wrong. The model has the jumps after that one by itself, and they
        // take about four cycles.
        let wrong = 2.0 * (took("a jump that nobody can guess")? - took("a jump that is easy")?);
        self.put("wrong_guess_all", wrong);
        self.put("wrong_guess", wrong - 4.0);
        self.put("handed_over", took("store, load the same with an index")?);
        self.put("handed_over_same", (took("store, load the same")? - 0.5).max(0.0));
        self.put("handed_over_parts", took("two stores of 4, load 8")? - 2.0);
        self.put("stores_kept", 6.0 / took("6 stores, one line")?);

        let (short, long) = (took("copy 2 KB")?, took("copy 16 KB")?);
        let copied = 14336.0 / (long - short).max(1.0);
        self.put("copy_bytes", copied);
        self.put("copy_start", short - 2048.0 / copied);

        let yes = |b: bool| if b { "true" } else { "false" };
        self.set("habits", "small_additions_free", yes(took("add r,1")? < 0.6));
        let two_flags = took("cmp, cmovbe")? - took("cmp, cmovb")? > 0.5;
        self.set("habits", "two_flags_two_steps", yes(two_flags));
        self.set("habits", "scaled_address", &((took("load from a scaled place")? - took("load, and it says where to load")?).round().max(0.0) as u64).to_string());

        // Not every flood keeps all of them busy, so the best one counts.
        self.units("alu", six("6 mov r,imm")?.max(six("6 add r,r")?), None);
        for (unit, name) in [("shift", "6 mov, shl"), ("jump", "6 cmp, jump not taken"), ("jump_maybe", "6 cmp, jump not taken"), ("one", "6 imul"), ("lea", "6 lea [b+i*4]")] { self.units(unit, six(name)?, Some("alu")) }
        for (unit, name) in [("load", "6 loads"), ("store_data", "6 stores, one line"), ("vector", "6 paddd")] { self.units(unit, six(name)?, None) }
        // Three of these and three others take longer than a cycle if they want the same places.
        if took("3 paddd, 3 mov")? > 1.1 { let count = self.count("vector"); self.units("vector", count, Some("alu")) }
        for (unit, name) in [("shuffle", "6 pshufd"), ("vector_shift", "6 pslld"), ("vector_multiply", "6 movdqa, pmuludq")] { self.units(unit, six(name)?, Some("vector")) }
        for (names, name) in [(&["set", "set_two"][..], "6 setb"), (&["cmov", "cmov_two", "adc", "sbb"], "6 cmovb")] {
            let unit = if six(name)? == self.count("shift") { "shift" } else { "alu" };
            self.done_by(names, unit);
        }

        self.takes(&["load"], took("load, and it says where to load")?);
        self.takes(&["shl", "shr", "sar", "ror", "rol", "rorx", "bt"], took("shl r,3")?);
        self.takes(&["movzx", "movsx", "movsxd"], took("movzx r32,r8")?);
        self.takes(&["adc", "sbb"], took("adc r,r")?);
        self.takes(&["shift_cl"], took("shl r,cl")?);
        self.takes(&["lea_scaled"], took("lea [b+i*4]")?);
        self.takes(&["imul"], took("imul r,r")?);
        self.takes(&["mul64", "mul32"], took("mul, high half")?);
        // Both have an `or` that is needed for the next.
        self.takes(&["div64"], took("div r64")? - 1.0);
        let signed = self.latency("idiv32") - self.latency("div32");
        self.takes(&["div32"], took("div r32")? - 1.0);
        self.takes(&["idiv32"], took("div r32")? - 1.0 + signed);
        self.takes(&["popcnt"], took("popcnt")?);
        self.takes(&["tzcnt"], took("tzcnt")?);
        self.takes(&["bswap32"], took("bswap r32")?);
        self.takes(&["bswap64"], took("bswap r64")?);
        self.takes(&["set", "set_two"], took("cmp, setb, movzx")? - 2.0);
        self.takes(&["cmov", "cmov_two"], took("cmp, cmovb")? - 1.0);
        self.takes(&["paddd", "paddq", "paddb", "psubb", "pand", "por", "pxor", "xorps"], took("paddd")?);
        self.takes(&["pslld", "psrld", "psrlq", "psrlw"], took("pslld")?);
        self.takes(&["pshufd", "punpckldq", "punpckhdq", "punpcklbw", "punpcklwd", "psrldq"], took("pshufd")?);
        self.takes(&["pmuludq"], took("pmuludq")?);
        self.takes(&["psadbw"], took("psadbw")?);
        // Only the way there and back can be measured. The two halves keep the difference that they had.
        let (to, from) = (self.latency("to_vector"), self.latency("from_vector"));
        let there = (to + (took("movq there and back")? - to - from) / 2.0).floor().max(1.0);
        self.takes(&["to_vector"], there);
        self.takes(&["from_vector"], took("movq there and back")? - there);
        self.takes(&["load_vector"], took("load 16 bytes, and back")? - self.latency("from_vector"));
        Ok(())
    }

    /// The numbers that the small model has (lib/std/cost/processor.hthr), as Heather writes them.
    pub fn speeds(&self) -> String {
        let numbers = [("all", self.number("processor", "width")), ("simple", self.count("alu") as u64), ("shift", self.count("shift") as u64), ("multiply", self.count("one") as u64),
            ("load", self.count("load") as u64), ("store", self.count("store_data") as u64), ("wrong_guess", self.number("processor", "wrong_guess_all")), ("off", self.number("model", "off"))];
        format!("Speeds {{ {} }}", numbers.map(|(name, n)| format!("{name}: {n}")).join(", "))
    }

    /// The file for this processor, with everything that was measured at the end.
    pub fn file(&self, processor: &str, from: &str, cycles: &BTreeMap<String, f64>) -> String {
        const NOTE: &str = "# Cycles for each loop of profiles/loops.txt.";
        // A measured profile can itself be the starting point. Keep the other
        // tables, including any that follow an old measurement.
        let mut own = String::new();
        let mut old = false;
        for line in self.lines.iter().skip_while(|l| l.starts_with('#')) {
            if let Some(table) = line.trim_start().strip_prefix('[') {
                old = table.split(']').next() == Some("measured");
            }
            if !old && line != NOTE {
                own.push_str(line);
                own.push('\n');
            }
        }
        let own = own.trim_end();
        let measured: String = cycles.iter().map(|(name, c)| format!("\"{name}\" = {c:.2}\n")).collect();
        format!("# {processor}, measured by `heather processor`. What a few loops don't show is from {from}.\n{own}\n\n{NOTE}\n[measured]\n{measured}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn measuring_again_replaces_all_previous_measurements() {
        let old = "[processor]\nwidth = 4\n[measured]\nold = 2\n[other]\nkeep = 3\n[measured]\nolder = 4";
        let profile = Profile { lines: old.lines().map(str::to_owned).collect() };
        let cycles = BTreeMap::from([("add".to_owned(), 1.0)]);
        let fresh = profile.file("test", "old.toml", &cycles);
        assert!(fresh.contains("[processor]\nwidth = 4\n[other]\nkeep = 3"));
        assert!(!fresh.contains("older ="));
        assert_eq!(fresh.split_once("[measured]\n").unwrap().1, "\"add\" = 1.00\n");
        let profile = Profile { lines: fresh.lines().map(str::to_owned).collect() };
        assert_eq!(profile.file("test", "old.toml", &cycles), fresh);
    }

    /// The library has the numbers of these profiles too, for theorems and for the optimizer.
    #[test]
    fn the_library_has_the_same_speeds() {
        // Without the layout, which is up to `heather fmt`.
        let plain = |text: &str| text.split_whitespace().collect::<String>().replace(",}", "}");
        let library = plain(include_str!("../../../../lib/std/cost/processor.hthr"));
        for (name, _) in KNOWN {
            let line = format!("fn {name} → Speeds {{ {} }}", Profile::named(name).unwrap().speeds());
            assert!(library.contains(&plain(&line)), "lib/std/cost/processor.hthr has no\n{line}");
        }
    }

    /// A loop that takes longer changes one number, and the remarks and the other numbers stay.
    #[test]
    fn a_number_is_changed_in_its_place() {
        let mut p = Profile::named("zen3").unwrap();
        let before = p.lines.clone();
        p.takes(&["imul"], 5.02);
        p.units("alu", 6, None);
        p.units("shift", 3, Some("alu"));
        assert_eq!((p.get("instructions", "imul"), p.get("units", "shift")), (Some("[\"one\", 5]"), Some("[1, 2, 0]")));
        assert_eq!(p.count("alu"), 6);
        assert_eq!(p.lines.iter().zip(&before).filter(|(a, b)| a != b).count(), 3);
    }
}
