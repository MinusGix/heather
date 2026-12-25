//! What closed terms compute to, so that nobody works it out twice.
//!
//! `heather build` asks the kernel to run the compiler, and most of what it asks after
//! an edit it has asked before. An answer belongs to the content of a definition
//! (see `content.rs`): that is all that the kernel goes by, through every constant
//! behind it. So it doesn't matter where the definition was, or what changed elsewhere.
//!
//! No proof rests on these. The kernel computes again whatever a proof says.
//!
//! Whole files are kept too, for a build in which nothing changed.
use super::{Hash, Module, Node, digest, field, folder, k, storage::publish};
use std::{fs, path::{Path, PathBuf}};

/// Once there are this many, the older half goes.
const MOST: usize = 4096;

/// A number and the steps that it took, or just that it takes more steps than this.
#[derive(Debug, PartialEq)]
pub(super) struct Answer { pub words: Option<Vec<u64>>, pub steps: u64 }

fn path(dir: &Path, content: &Hash, ending: &str) -> PathBuf {
    let hex: String = content.iter().map(|b| format!("{b:02x}")).collect();
    dir.join(format!("{hex}.{ending}"))
}

/// The data of a file with its checksum, if it is there and whole. Those that are still asked for stay.
fn read(path: &Path) -> Option<Vec<u8>> {
    let mut bytes = fs::read(path).ok()?;
    let (data, sum) = bytes.split_last_chunk::<32>()?;
    if digest(data) != *sum { return None }
    bytes.truncate(bytes.len() - 32);
    let _ = fs::File::options().append(true).open(path).and_then(|f| f.set_modified(std::time::SystemTime::now()));
    Some(bytes)
}

/// If this fails, the next one works it out again.
fn write(dir: &Path, path: &Path, mut bytes: Vec<u8>) {
    bytes.extend(digest(&bytes));
    if publish(path, &bytes).is_ok() { let _ = thin(dir, MOST); }
}

/// The files that something was made into before, by a hash of all that they depend on.
pub fn kept(cache: &Path, of: &Hash) -> Option<Vec<Vec<u8>>> {
    let bytes = read(&path(&folder::answers(cache), of, "k1b"))?;
    let (mut rest, mut files) = (&bytes[..], vec![]);
    while !rest.is_empty() {
        let len = u64::from_le_bytes(rest.split_off(..8)?.try_into().unwrap());
        files.push(rest.split_off(..usize::try_from(len).ok()?)?.to_vec());
    }
    Some(files)
}

/// Keep them for the next time.
pub fn keep(cache: &Path, of: &Hash, files: &[&[u8]]) {
    let dir = folder::answers(cache);
    let mut bytes = vec![];
    for file in files { field(&mut bytes, file) }
    write(&dir, &path(&dir, of, "k1b"), bytes)
}

impl Answer {
    /// What a declaration computes to in at most so many steps, if it is a number.
    pub fn compute(module: &mut Module, id: u32, most: u64) -> k::Result<Option<Self>> {
        let mut fuel = k::Fuel::new(most);
        let value = match module.evaluate(id, &mut fuel) {
            Err(k::Error::Fuel) => return Ok(Some(Self { words: None, steps: most })),
            value => value?,
        };
        let words = match &*value {
            &Node::NatLit(n) => vec![n],
            Node::NatBig(words) => words.clone(),
            Node::Zero => vec![],
            _ => return Ok(None),
        };
        Ok(Some(Self { words: Some(words), steps: most - fuel.remaining() }))
    }

    /// Whether this says what comes out within so many steps.
    pub fn settles(&self, most: u64) -> bool { if self.words.is_some() { self.steps <= most } else { self.steps >= most } }

    /// Missing and damaged ones are the same: the kernel computes it again.
    pub fn read(dir: &Path, content: &Hash) -> Option<Self> {
        let data = read(&path(dir, content, "k1a"))?;
        if data.len() % 8 != 0 { return None }
        let mut words = data.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap()));
        let steps = words.next()?;
        let found = words.next()? == 1;
        Some(Self { words: found.then(|| words.collect()), steps })
    }

    pub fn keep(&self, dir: &Path, content: &Hash) {
        let bytes = [self.steps, self.words.is_some().into()].iter().chain(self.words.iter().flatten()).flat_map(|w| w.to_le_bytes()).collect();
        write(dir, &path(dir, content, "k1a"), bytes)
    }
}

fn thin(dir: &Path, most: usize) -> std::io::Result<()> {
    let mut all = fs::read_dir(dir)?.map(|entry| { let entry = entry?; Ok((entry.metadata()?.modified()?, entry.path())) }).collect::<std::io::Result<Vec<_>>>()?;
    if all.len() <= most { return Ok(()) }
    all.sort();
    all.truncate(all.len() - most / 2);
    all.iter().filter(|(_, path)| path.extension().is_some_and(|x| x == "k1a" || x == "k1b")).try_for_each(|(_, path)| fs::remove_file(path))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn answers_come_back_and_the_older_half_goes() {
        let dir = std::env::temp_dir().join(format!("k1-answers-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        for i in 0..5 {
            Answer { words: (i != 3).then(|| vec![u64::from(i), 7]), steps: 100 }.keep(&dir, &[i; 32]);
            let time = std::time::SystemTime::now() - std::time::Duration::from_secs(60 * u64::from(9 - i));
            fs::File::options().append(true).open(path(&dir, &[i; 32], "k1a")).unwrap().set_modified(time).unwrap();
        }
        // Whoever is asked for again isn't old.
        let first = Answer::read(&dir, &[0; 32]).unwrap();
        assert_eq!(first, Answer { words: Some(vec![0, 7]), steps: 100 });
        assert!(first.settles(100) && first.settles(200) && !first.settles(99));
        // This one says only that 100 steps aren't enough.
        let third = Answer::read(&dir, &[3; 32]).unwrap();
        assert!(third.words.is_none() && third.settles(100) && third.settles(50) && !third.settles(101));
        thin(&dir, 5).unwrap();
        let time = std::time::SystemTime::now() - std::time::Duration::from_secs(600);
        fs::File::options().append(true).open(path(&dir, &[3; 32], "k1a")).unwrap().set_modified(time).unwrap();
        thin(&dir, 5).unwrap();
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 5);
        thin(&dir, 4).unwrap();
        let left: Vec<_> = (0..5).filter(|&i| Answer::read(&dir, &[i; 32]).is_some()).collect();
        assert_eq!(left, [0, 4]);
        fs::write(path(&dir, &[4; 32], "k1a"), b"damaged").unwrap();
        assert!(Answer::read(&dir, &[4; 32]).is_none());
        let cache = dir.join("cache");
        fs::create_dir_all(folder::answers(&cache)).unwrap();
        assert!(kept(&cache, &[7; 32]).is_none());
        keep(&cache, &[7; 32], &[b"one", b"", b"three"]);
        assert_eq!(kept(&cache, &[7; 32]).unwrap(), [&b"one"[..], b"", b"three"]);
        fs::remove_dir_all(dir).unwrap();
    }
}
