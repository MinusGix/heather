//! What the compiler said about a routine that a module has the code of, such as those of the library.
//!
//! A build tries several times until its routines are small enough, and each try asks about all of them. Most
//! are the same as before. So an answer is kept for the next try and, in one file for each program, for the next build.
//! **Nothing rests on it:** the kernel checks the proof about each routine as if the answer was new.
use super::*;
use std::{collections::{BTreeMap, HashMap}, hash::{DefaultHasher, Hash, Hasher}, path::{Path, PathBuf}};

/// The answers by what was asked, with the steps that each one took.
#[derive(Default)]
pub(super) struct Answers { file: PathBuf, known: HashMap<String, (Vec<u8>, u64)>, used: BTreeMap<String, (Vec<u8>, u64)>, new: bool, refused: bool, forgotten: bool }

fn hash(of: impl Fn(&mut DefaultHasher)) -> String {
    let half = |seed: u8| { let mut h = DefaultHasher::new(); seed.hash(&mut h); of(&mut h); h.finish() };
    format!("{:016x}{:016x}", half(0), half(1))
}
fn hex(bytes: &[u8]) -> String { bytes.iter().map(|b| format!("{b:02x}")).collect() }
fn unhex(text: &str) -> Option<Vec<u8>> { text.as_bytes().chunks(2).map(|two| u8::from_str_radix(std::str::from_utf8(two).ok()?, 16).ok()).collect() }

impl Answers {
    /// Those of the last build. The first line says that the others are as they were written.
    pub fn read(file: PathBuf) -> Self {
        let text = fs::read_to_string(&file).unwrap_or_default();
        let entry = |line: &str| { let mut parts = line.split(' '); Some((parts.next()?.to_owned(), (unhex(parts.next()?)?, parts.next()?.parse().ok()?))) };
        let known = text.split_once('\n').filter(|(first, rest)| *first == hash(|h| rest.hash(h))).and_then(|(_, rest)| rest.lines().map(entry).collect());
        Self { file, known: known.unwrap_or_default(), ..Self::default() }
    }

    /// Another try begins.
    pub fn again(&mut self) { self.used.clear() }

    /// The kernel doesn't accept the proof about these answers.
    pub fn refuse(&mut self) { self.refused = true }

    /// Whether to try again without them. That is done once, since then each answer is new.
    pub fn wrong(&mut self) -> bool {
        if !std::mem::take(&mut self.refused) || self.forgotten { return false }
        self.known.clear();
        self.forgotten = true;
        true
    }

    pub fn get(&mut self, key: &str) -> Option<(Vec<u8>, u64)> {
        let found = self.known.get(key)?.clone();
        self.used.insert(key.to_owned(), found.clone());
        Some(found)
    }

    pub fn put(&mut self, key: String, answer: &[u8], steps: u64) {
        if self.known.contains_key(&key) { return }
        self.known.insert(key.clone(), (answer.to_vec(), steps));
        self.used.insert(key, (answer.to_vec(), steps));
        self.new = true;
    }

    /// Keep what the last try needed. Failing to write it is no reason to fail a build.
    pub fn write(&self) {
        if !self.new { return }
        let rest: String = self.used.iter().map(|(key, (answer, steps))| format!("{key} {} {steps}\n", hex(answer))).collect();
        let _ = write_whole(&self.file, &format!("{}\n{rest}", hash(|h| rest.hash(h))));
    }
}

/// Everything that an answer can depend on: for each file what it imports, and its text as a number.
pub(super) struct Texts { files: HashMap<String, (Vec<String>, String)>, common: String }

impl Texts {
    pub fn of(q: &Questions) -> Self {
        let files = q.files.iter().map(|f| (f.name.clone(), (f.imports.clone(), hash(|h| f.text.hash(h))))).collect();
        let mut all = Self { files, common: String::new() };
        // The compiler, and the rules that it uses, wherever they are.
        let rules = q.files.iter().filter(|f| f.text.contains("rule theorem")).map(|f| &f.name);
        let from: Vec<_> = q.compiler.iter().chain(rules).map(String::as_str).collect();
        // Another version of the checker can make other code of a function.
        let version = heather_k1_modules::folder(Path::new(""));
        let texts = all.reached(&from);
        all.common = hash(|h| (&version, &q.rules, &texts).hash(h));
        all
    }

    /// These files with all that they import.
    fn reached<'a>(&'a self, from: &[&'a str]) -> BTreeMap<&'a str, &'a str> {
        let (mut seen, mut open) = (BTreeMap::new(), from.to_vec());
        while let Some(name) = open.pop() {
            let Some((imports, text)) = self.files.get(name) else { continue };
            if seen.insert(name, text.as_str()).is_none() { open.extend(imports.iter().map(String::as_str)) }
        }
        seen
    }

    /// The file that a declaration is in.
    fn file(&self, name: &str) -> Option<&str> {
        name.rmatch_indices("::").find_map(|(at, _)| self.files.get_key_value(&name[..at])).map(|(name, _)| name.as_str())
    }

    /// By what to find the answer to this question. `names` are the declarations in it.
    pub fn key(&self, question: &str, names: &[&str]) -> Option<String> {
        let from = names.iter().map(|name| self.file(name)).collect::<Option<Vec<_>>>()?;
        let texts = self.reached(&from);
        Some(hash(|h| (&self.common, question, &texts).hash(h)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The next build finds what this one needed. A file that somebody changed is as good as none, and a wrong answer is
    /// asked for once more and not for ever.
    #[test]
    fn answers_are_kept_and_forgotten() {
        let scratch = Scratch::new().unwrap();
        let file = scratch.0.join("routines/program.answers");
        let mut first = Answers::read(file.clone());
        assert_eq!(first.get("a"), None);
        first.put("a".into(), &[1, 0, 255], 7);
        first.again();
        first.put("b".into(), &[2], 8);
        first.write();

        // Only the last try counts, which didn't ask for `a`.
        let mut next = Answers::read(file.clone());
        assert_eq!((next.get("a"), next.get("b")), (None, Some((vec![2], 8))));
        assert!(!next.wrong());
        next.refuse();
        assert!(next.wrong() && next.get("b").is_none());
        next.put("b".into(), &[3], 8);
        next.refuse();
        assert!(!next.wrong());

        fs::write(&file, fs::read_to_string(&file).unwrap().replace(" 02 ", " 03 ")).unwrap();
        assert_eq!(Answers::read(file).get("b"), None);
    }
}
