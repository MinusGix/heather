//! What an earlier check found out about a module, so that a check of
//! unchanged files opens nothing.
//!
//! A receipt belongs to the text of a module and to what its imports offered.
//! While both are the same, the module is still correct, and it offers the
//! same as before. So after an edit only the edited module is checked, and
//! others only if it offers something else. A receipt says nothing about
//! declarations: a module that is needed for one without a receipt is read
//! from its segment.
use super::{Declared, Hash, Segment, Warning, digest, field, storage::{publish, read_warnings, write_warnings}};
use std::{fs, io::Result, path::{Path, PathBuf}};

/// All that an importer can depend on, including through its other imports.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Offer {
    names: Hash,
    /// Proofs matter to importers only where axioms are in use: a tactic
    /// from a module may then rest on one.
    proofs: Hash,
    assumes: bool,
    /// Kernel `Decl::Axiom` entries in this module's compiled segment.
    axioms: usize,
}

#[derive(Debug)]
pub struct Receipt {
    pub text: Hash,
    /// The text, and what the imports offered.
    stamp: Hash,
    pub offer: Offer,
    pub declared: Declared,
    pub warnings: Vec<Warning>,
    /// Whether `test theorem`s in this module were checked (always true when `declared.tests == 0`).
    pub tests_checked: bool,
}

/// Compare this with the one in the receipt.
pub fn stamp(name: &str, text: Hash, imports: &[(&str, Offer)]) -> Hash {
    let mut bytes = super::KEY.to_vec();
    field(&mut bytes, name.as_bytes());
    bytes.extend(text);
    let assumes = imports.iter().any(|(_, offer)| offer.assumes);
    bytes.push(assumes.into());
    for (name, offer) in imports {
        field(&mut bytes, name.as_bytes());
        bytes.extend(offer.names);
        if assumes { bytes.extend(offer.proofs) }
    }
    digest(&bytes)
}

impl Offer {
    pub fn of(segment: &Segment, declared: &Declared, imports: &[(&str, Offer)]) -> Self {
        let (mut names, mut proofs) = (segment.outline(), Vec::new());
        for row in segment.declarations() {
            proofs.push(row.proof.is_some().into());
            proofs.extend(row.proof.unwrap_or_default());
        }
        for (_, offer) in imports {
            names.extend(offer.names);
            proofs.extend(offer.proofs);
        }
        let axioms = segment.kernel_axioms();
        let assumes = axioms > 0 || !declared.axioms.is_empty() || imports.iter().any(|(_, offer)| offer.assumes);
        Self { names: digest(&names), proofs: digest(&proofs), assumes, axioms }
    }
}

fn path(dir: &Path, name: &str) -> PathBuf {
    let hex: String = digest(name.as_bytes())[..16].iter().map(|b| format!("{b:02x}")).collect();
    dir.join(format!("{hex}.k1t"))
}

impl Receipt {
    pub fn new(text: Hash, stamp: Hash, offer: Offer, mut declared: Declared, warnings: Vec<Warning>, tests_checked: bool) -> Self {
        declared.kernel_axioms = offer.axioms;
        let tests_checked = tests_checked || declared.tests == 0;
        Self { text, stamp, offer, declared, warnings, tests_checked }
    }

    pub fn matches(&self, stamp: Hash) -> bool { self.stamp == stamp }

    /// Missing and damaged receipts are the same: the module is looked at again.
    pub fn read(dir: &Path, name: &str) -> Option<Self> {
        let bytes = fs::read(path(dir, name)).ok()?;
        let (mut data, sum) = bytes.split_last_chunk::<32>()?;
        if digest(data) != *sum { return None }
        let data = &mut data;
        let (text, stamp, names, proofs) = (hash(data)?, hash(data)?, hash(data)?, hash(data)?);
        let assumes = *data.split_off_first()? != 0;
        let tests_checked = *data.split_off_first()? != 0;
        let warnings = read_warnings(data).ok()?;
        if heather_elab_v2_arena::strict() && !warnings.is_empty() { return None }
        let count = number(data)?;
        let tests = number(data)?;
        let kernel_axioms = number(data)?;
        let mut axioms = Vec::new();
        while !data.is_empty() {
            let len = number(data)?;
            axioms.push(String::from_utf8(data.split_off(..len)?.to_vec()).ok()?)
        }
        Some(Self {
            text, stamp,
            offer: Offer { names, proofs, assumes, axioms: kernel_axioms },
            declared: Declared { count, tests, axioms, kernel_axioms },
            warnings,
            tests_checked,
        })
    }

    pub fn write(&self, dir: &Path, name: &str) -> Result<()> {
        let mut bytes = [self.text, self.stamp, self.offer.names, self.offer.proofs].concat();
        bytes.push(self.offer.assumes.into());
        bytes.push(self.tests_checked.into());
        write_warnings(&mut bytes, &self.warnings);
        bytes.extend((self.declared.count as u64).to_le_bytes());
        bytes.extend((self.declared.tests as u64).to_le_bytes());
        bytes.extend((self.declared.kernel_axioms as u64).to_le_bytes());
        for axiom in &self.declared.axioms { field(&mut bytes, axiom.as_bytes()) }
        bytes.extend(digest(&bytes));
        publish(&path(dir, name), &bytes).map(drop)
    }
}

fn hash(data: &mut &[u8]) -> Option<Hash> { data.split_off(..32)?.try_into().ok() }
fn number(data: &mut &[u8]) -> Option<usize> {
    usize::try_from(u64::from_le_bytes(data.split_off(..8)?.try_into().ok()?)).ok()
}
