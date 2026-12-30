use heather_k1::hash::HashMap;
use std::{fs, path::Path};

#[derive(Default)]
pub struct Args<'a> {
    options: HashMap<&'a str, &'a str>,
    pub exports: Vec<&'a str>,
    pub externs: Vec<&'a str>,
    pub paths: Vec<&'a str>,
}

impl<'a> Args<'a> {
    pub fn parse(args: &[&'a str], switches: &[&str], values: &[&str]) -> Result<Self, String> {
        let mut result = Self::default();
        let mut iter = args.iter().copied();
        while let Some(key) = iter.next() {
            if key == "--" {
                result.paths.extend(iter);
                break;
            }
            if !key.starts_with('-') {
                result.paths.push(key);
                continue;
            }
            let value = if switches.contains(&key) {
                ""
            } else if values.contains(&key) {
                iter.next()
                    .filter(|v| !v.is_empty() && !v.starts_with("--") && *v != "-o")
                    .ok_or_else(|| format!("missing value for {key}"))?
            } else {
                return Err(format!("unknown option {key}"));
            };
            if key == "--export" {
                if result.exports.contains(&value) {
                    return Err(format!("duplicate export {value}"));
                }
                result.exports.push(value);
            } else if key == "--extern" {
                result.externs.push(value);
            } else if result.options.insert(key, value).is_some() {
                return Err(format!("duplicate option {key}"));
            }
        }
        Ok(result)
    }
    pub fn get(&self, key: &str) -> Option<&'a str> {
        self.options.get(key).copied()
    }
    pub fn has(&self, key: &str) -> bool {
        self.options.contains_key(key)
    }
    pub fn one(&self) -> Result<&'a str, String> {
        match self.paths.as_slice() {
            [path] => Ok(path),
            [] => Err("missing input path".into()),
            _ => Err("expected exactly one input path".into()),
        }
    }
    pub fn files(&self) -> Result<Vec<String>, String> {
        if self.paths.is_empty() {
            return Err("missing input path".into());
        }
        let mut files = Vec::new();
        for path in &self.paths {
            if Path::new(path).is_dir() {
                let before = files.len();
                collect(Path::new(path), &mut files).map_err(|e| format!("{path}: {e}"))?;
                if files.len() == before {
                    return Err(format!("{path}: no .hthr files"));
                }
            } else {
                files.push(path.to_string())
            }
        }
        files.sort();
        files.dedup();
        Ok(files)
    }
    /// The .hthr files in a folder, which may have none.
    pub fn collect(dir: &Path) -> Result<Vec<String>, String> {
        let mut files = Vec::new();
        collect(dir, &mut files).map_err(|e| format!("{}: {e}", dir.display()))?;
        files.sort();
        Ok(files)
    }
}

fn collect(dir: &Path, files: &mut Vec<String>) -> std::io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let kind = entry.file_type()?;
        let path = entry.path();
        if kind.is_dir() {
            collect(&path, files)?
        } else if kind.is_file() && path.extension().is_some_and(|ext| ext == "hthr") {
            files.push(
                path.into_os_string()
                    .into_string()
                    .map_err(|_| std::io::Error::other("expected UTF-8 path"))?,
            );
        }
    }
    Ok(())
}
