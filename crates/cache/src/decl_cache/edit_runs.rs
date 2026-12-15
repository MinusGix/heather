//! Both kinds of patch describe the current order relative to one immutable
//! target directory. Zero consumes an inline record. A positive count copies
//! that many consecutive base records at the given ordinal and span shift.
//! Gaps delete base records. No payload can be copied more than once.

use super::Reader;

#[derive(Default)]
pub(super) struct Runs {
    bytes: Vec<u8>,
    pending: Option<(usize, i64)>,
    next: usize,
    copied: usize,
}

impl Runs {
    fn flush(&mut self) {
        if let Some((start, shift)) = self.pending.take() {
            self.bytes.extend_from_slice(&((self.next - start) as u64).to_le_bytes());
            self.bytes.extend_from_slice(&(start as u64).to_le_bytes());
            self.bytes.extend_from_slice(&shift.to_le_bytes());
        }
    }

    pub fn copy(&mut self, ordinal: usize, shift: i64) -> Option<()> {
        if ordinal < self.next {
            return None; // compact on reorder
        }
        if ordinal != self.next || self.pending.is_none_or(|(_, old)| old != shift) {
            self.flush();
            self.pending = Some((ordinal, shift));
        }
        self.next = ordinal + 1;
        self.copied += 1;
        Some(())
    }

    pub fn inline(&mut self) {
        self.flush();
        self.bytes.extend_from_slice(&0u64.to_le_bytes());
    }

    pub fn finish(mut self, base_len: usize) -> Option<Vec<u8>> {
        self.flush();
        (self.copied >= base_len - base_len / 4).then_some(self.bytes)
    }
}

/// Bound allocation before expanding the runs. An explicit output length
/// distinguishes a deletion at the end from a short sequence of runs.
pub(super) fn output_len(len: usize, base_len: usize, limit: usize) -> Option<usize> {
    (len <= limit && len.abs_diff(base_len) <= base_len / 4).then_some(len)
}

/// Stream in order, bounding both expansion and the number of skipped base
/// records. Callers build a private snapshot and discard it on any error.
pub(super) fn read(
    bytes: &[u8], base_len: usize, len: usize,
    mut emit: impl FnMut(Option<(usize, i64)>) -> Option<()>,
) -> Option<()> {
    let mut r = Reader(bytes);
    let mut next = 0;
    let mut copied = 0;
    let mut inline = 0;
    while !r.0.is_empty() {
        let count = r.size()?;
        if count.max(1) > len.checked_sub(copied + inline)? {
            return None;
        }
        if count == 0 {
            inline += 1;
            if inline > base_len / 4 {
                return None;
            }
            emit(None)?;
        } else {
            let start = r.size()?;
            let shift = i64::from_le_bytes(r.take(8)?.try_into().ok()?);
            let end = start.checked_add(count)?;
            if start < next || end > base_len {
                return None;
            }
            for i in start..end {
                emit(Some((i, shift)))?;
            }
            next = end;
            copied += count;
        }
    }
    (copied + inline == len && copied >= base_len - base_len / 4).then_some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ranges_are_ordered_bounded_and_consumed_exactly_once() {
        let mut runs = Runs::default();
        runs.copy(0, 0).unwrap();
        runs.copy(1, 0).unwrap();
        runs.inline();
        runs.copy(3, -10).unwrap();
        assert!(runs.copy(3, 0).is_none());
        let bytes = runs.finish(4).unwrap();
        let mut decoded = Vec::new();
        read(&bytes, 4, 4, |v| Some(decoded.push(v))).unwrap();
        assert_eq!(decoded, [Some((0, 0)), Some((1, 0)), None, Some((3, -10))]);

        let valid = |b: &[u8], len| read(b, 4, len, |_| Some(())).is_some();
        assert!(!valid(&bytes, 3));
        assert!(!valid(&bytes, 5));
        for end in 0..bytes.len() {
            assert!(!valid(&bytes[..end], 4));
        }
        for bad in [1, 4, u64::MAX] {
            let mut invalid = bytes.clone();
            let start = invalid.len() - 16;
            invalid[start..start + 8].copy_from_slice(&bad.to_le_bytes());
            assert!(!valid(&invalid, 4), "overlap, past end or overflow");
        }
        assert!(!valid(&[0; 16], 2), "too many inline records");
        assert!(!valid(&bytes[..24], 2), "too many deletions");
        assert!(output_len(5, 4, 4).is_none());
        assert!(output_len(6, 4, 6).is_none());
    }
}
