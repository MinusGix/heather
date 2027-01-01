//! K1DB v2. All integers little endian. Header: magic, u32 version, count,
//! file length, u64 directory checksum. Dense zero-based IDs index rows of
//! three absolute u32 offsets (interface, body, end), u16 kind and flags,
//! then two u64 content hashes (interface, body). Payloads are packed
//! in ID order. Checksums detect corruption, never establish trust.
#![forbid(unsafe_code)]

const HEADER: usize = 24;
const ROW: usize = 32;
const VERSION: u32 = 2;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Header,
    Bounds,
    Checksum,
    TooLarge,
}

pub struct Decl<'a> {
    pub kind: u16,
    pub flags: u16,
    pub interface: &'a [u8],
    pub body: &'a [u8],
}

pub fn checksum(bytes: &[u8]) -> u64 {
    hash(bytes)
}

fn hash(bytes: &[u8]) -> u64 {
    const P1: u64 = 0x9e37_79b1_85eb_ca87;
    const P2: u64 = 0xc2b2_ae3d_27d4_eb4f;
    const P3: u64 = 0x1656_67b1_9e37_79f9;
    const P4: u64 = 0x85eb_ca77_c2b2_ae63;
    const P5: u64 = 0x27d4_eb2f_1656_67c5;
    #[inline(always)]
    fn round(acc: u64, lane: u64) -> u64 {
        acc.wrapping_add(lane.wrapping_mul(P2))
            .rotate_left(31)
            .wrapping_mul(P1)
    }
    #[inline(always)]
    fn read_u64(b: &[u8]) -> u64 {
        u64::from_le_bytes(b.try_into().unwrap())
    }
    let (chunks, mut rest) = bytes.as_chunks::<32>();
    let mut h = if !chunks.is_empty() {
        let mut v1 = P1.wrapping_add(P2);
        let mut v2 = P2;
        let mut v3 = 0u64;
        let mut v4 = 0u64.wrapping_sub(P1);
        for c in chunks {
            v1 = round(v1, read_u64(&c[0..8]));
            v2 = round(v2, read_u64(&c[8..16]));
            v3 = round(v3, read_u64(&c[16..24]));
            v4 = round(v4, read_u64(&c[24..32]));
        }
        let mut acc = v1
            .rotate_left(1)
            .wrapping_add(v2.rotate_left(7))
            .wrapping_add(v3.rotate_left(12))
            .wrapping_add(v4.rotate_left(18));
        for v in [v1, v2, v3, v4] {
            acc ^= round(0, v);
            acc = acc.wrapping_mul(P1).wrapping_add(P4);
        }
        acc
    } else {
        P5
    };
    h = h.wrapping_add(bytes.len() as u64);
    while rest.len() >= 8 {
        let (w, tail) = rest.split_at(8);
        h ^= round(0, read_u64(w));
        h = h.rotate_left(27).wrapping_mul(P1).wrapping_add(P4);
        rest = tail;
    }
    for &b in rest {
        h ^= u64::from(b).wrapping_mul(P5);
        h = h.rotate_left(11).wrapping_mul(P1);
    }
    h ^= h >> 33;
    h = h.wrapping_mul(P2);
    h ^= h >> 29;
    h = h.wrapping_mul(P3);
    h ^ (h >> 32)
}

fn directory_end(count: usize) -> Option<usize> {
    count.checked_mul(ROW)?.checked_add(HEADER)
}

pub fn encode(decls: &[Decl<'_>]) -> Result<Vec<u8>, Error> {
    encode_with_refs(decls).map(|(out, _)| out)
}

/// Encode `decls` and return each row's pinned [BodyRef] without re-parsing
/// or re-hashing the output buffer.
pub fn encode_with_refs(decls: &[Decl<'_>]) -> Result<(Vec<u8>, Vec<Option<BodyRef>>), Error> {
    let start = directory_end(decls.len()).ok_or(Error::TooLarge)?;
    let len = decls
        .iter()
        .try_fold(start, |pos, d| {
            pos.checked_add(d.interface.len())?
                .checked_add(d.body.len())
        })
        .ok_or(Error::TooLarge)?;
    let size = u32::try_from(len).map_err(|_| Error::TooLarge)?;
    let mut out = Vec::new();
    out.try_reserve_exact(len).map_err(|_| Error::TooLarge)?;
    out.extend(b"K1DB");
    out.extend(VERSION.to_le_bytes());
    out.extend((decls.len() as u32).to_le_bytes());
    out.extend(size.to_le_bytes());
    out.resize(HEADER, 0);
    // Every partial offset and the row count fit in the checked u32 total.
    let mut pos = start;
    let mut refs = Vec::with_capacity(decls.len());
    for d in decls {
        let body = pos + d.interface.len();
        let end = body + d.body.len();
        for offset in [pos, body, end] {
            out.extend((offset as u32).to_le_bytes());
        }
        out.extend(d.kind.to_le_bytes());
        out.extend(d.flags.to_le_bytes());
        let body_hash = hash(d.body);
        out.extend(hash(d.interface).to_le_bytes());
        out.extend(body_hash.to_le_bytes());
        refs.push((!d.body.is_empty()).then_some(BodyRef {
            offset: body as u32,
            len: d.body.len() as u32,
            checksum: body_hash,
        }));
        pos = end;
    }
    let checksum = hash(&out[HEADER..]);
    out[16..HEADER].copy_from_slice(&checksum.to_le_bytes());
    for d in decls {
        out.extend_from_slice(d.interface);
        out.extend_from_slice(d.body);
    }
    Ok((out, refs))
}

// Only used with fixed field positions in complete headers or rows.
fn field<const N: usize>(bytes: &[u8], pos: usize) -> [u8; N] {
    bytes[pos..pos + N].try_into().unwrap()
}

fn offset(bytes: &[u8], pos: usize) -> usize {
    u32::from_le_bytes(field(bytes, pos)) as usize
}

pub struct Segment<'a> {
    bytes: &'a [u8],
    directory: &'a [[u8; ROW]],
}

impl<'a> Segment<'a> {
    /// Validate all ranges and directory metadata without touching payloads.
    pub fn open(bytes: &'a [u8]) -> Result<Self, Error> {
        if bytes.len() < HEADER || &bytes[..4] != b"K1DB" || offset(bytes, 4) != VERSION as usize {
            return Err(Error::Header);
        }
        let mut next = directory_end(offset(bytes, 8)).ok_or(Error::Bounds)?;
        if offset(bytes, 12) != bytes.len() || next > bytes.len() {
            return Err(Error::Bounds);
        }
        let directory = &bytes[HEADER..next];
        if hash(directory) != u64::from_le_bytes(field(bytes, 16)) {
            return Err(Error::Checksum);
        }
        // directory_end guarantees whole rows. Byte arrays need no alignment.
        let (directory, _) = directory.as_chunks::<ROW>();
        for row in directory {
            let (start, body, end) = (offset(row, 0), offset(row, 4), offset(row, 8));
            if start != next || start > body || body > end || end > bytes.len() {
                return Err(Error::Bounds);
            }
            next = end;
        }
        if next != bytes.len() {
            return Err(Error::Bounds);
        }
        Ok(Self { bytes, directory })
    }

    pub fn len(&self) -> usize {
        self.directory.len()
    }
    pub fn is_empty(&self) -> bool {
        self.directory.is_empty()
    }

    pub fn get(&self, id: usize) -> Option<Entry<'a>> {
        let row = self.directory.get(id)?;
        // open validated these ranges in the same immutable bytes.
        let body = offset(row, 4);
        Some(Entry {
            kind: u16::from_le_bytes(field(row, 12)),
            flags: u16::from_le_bytes(field(row, 14)),
            interface: &self.bytes[offset(row, 0)..body],
            body: &self.bytes[body..offset(row, 8)],
            body_offset: body as u32,
            interface_hash: u64::from_le_bytes(field(row, 16)),
            body_hash: u64::from_le_bytes(field(row, 24)),
        })
    }
}

pub struct Entry<'a> {
    pub kind: u16,
    pub flags: u16,
    interface: &'a [u8],
    body: &'a [u8],
    interface_hash: u64,
    body_hash: u64,
    body_offset: u32,
}

impl<'a> Entry<'a> {
    /// Validate now and retain only the location for later file-backed reads.
    pub fn body_ref(&self) -> Result<Option<BodyRef>, Error> {
        let bytes = self.body()?;
        Ok((!bytes.is_empty()).then_some(BodyRef {
            offset: self.body_offset,
            len: bytes.len() as u32,
            checksum: self.body_hash,
        }))
    }

    pub fn content_hash(&self) -> (u64, u64) {
        (self.interface_hash, self.body_hash)
    }
    pub fn interface(&self) -> Result<&'a [u8], Error> {
        checked(self.interface, self.interface_hash)
    }
    pub fn body(&self) -> Result<&'a [u8], Error> {
        checked(self.body, self.body_hash)
    }
}

/// A nonempty body in the same file that was opened as a segment.
#[derive(Debug)]
pub struct BodyRef {
    offset: u32,
    len: u32,
    checksum: u64,
}

impl BodyRef {
    pub const fn offset(&self) -> u32 { self.offset }
    pub const fn len(&self) -> u32 { self.len }
    pub const fn is_empty(&self) -> bool { self.len == 0 }
    pub const fn checksum(&self) -> u64 { self.checksum }

    pub fn read(
        &self,
        file: &mut (impl std::io::Read + std::io::Seek),
    ) -> std::io::Result<Vec<u8>> {
        use std::io::{ErrorKind, SeekFrom};
        file.seek(SeekFrom::Start(self.offset.into()))?;
        let len = self.len as usize;
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(len)
            .map_err(|_| ErrorKind::OutOfMemory)?;
        bytes.resize(len, 0);
        file.read_exact(&mut bytes)?;
        checked(&bytes, self.checksum).map_err(|_| ErrorKind::InvalidData)?;
        Ok(bytes)
    }
}

fn checked(bytes: &[u8], expected: u64) -> Result<&[u8], Error> {
    if hash(bytes) == expected {
        Ok(bytes)
    } else {
        Err(Error::Checksum)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lazy_round_trip() {
        let ids: Vec<_> = (0..10_000u32).map(u32::to_le_bytes).collect();
        let decls: Vec<_> = ids
            .iter()
            .map(|body| Decl {
                kind: 1,
                flags: 2,
                interface: b"type",
                body,
            })
            .collect();
        let mut bytes = encode(&decls).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        let db = Segment::open(&bytes).unwrap();
        assert_eq!(db.len(), 10_000);
        assert!(db.get(usize::MAX).is_none());
        let entry = db.get(7432).unwrap();
        assert_eq!((entry.kind, entry.flags), (1, 2));
        assert_eq!(entry.body().unwrap(), ids[7432]);
        let last = db.get(9999).unwrap();
        assert_eq!(last.interface().unwrap(), b"type");
        assert_eq!(last.body(), Err(Error::Checksum));
    }

    #[test]
    fn pinned_body_checks_later_reads() {
        let bytes = encode(&[
            Decl {
                kind: 0,
                flags: 0,
                interface: b"x",
                body: b"",
            },
            Decl {
                kind: 1,
                flags: 0,
                interface: b"y",
                body: b"abc",
            },
        ])
        .unwrap();
        let db = Segment::open(&bytes).unwrap();
        assert!(db.get(0).unwrap().body_ref().unwrap().is_none());
        let body = db.get(1).unwrap().body_ref().unwrap().unwrap();
        let mut file = std::io::Cursor::new(bytes);
        assert_eq!(body.read(&mut file).unwrap(), b"abc");
        *file.get_mut().last_mut().unwrap() ^= 1;
        assert!(body.read(&mut file).is_err());
        file.get_mut().pop();
        assert!(body.read(&mut file).is_err());
    }

    #[test]
    fn malformed() {
        assert!(Segment::open(&encode(&[]).unwrap()).unwrap().is_empty());
        let mut bytes = encode(&[Decl {
            kind: 0,
            flags: 0,
            interface: b"x",
            body: b"",
        }])
        .unwrap();
        for end in 0..bytes.len() {
            assert!(Segment::open(&bytes[..end]).is_err());
        }
        for i in 0..HEADER + ROW {
            bytes[i] ^= 1;
            assert!(Segment::open(&bytes).is_err());
            bytes[i] ^= 1;
        }
        bytes[HEADER + 4..HEADER + 8].copy_from_slice(&u32::MAX.to_le_bytes());
        let sum = hash(&bytes[HEADER..HEADER + ROW]);
        bytes[16..HEADER].copy_from_slice(&sum.to_le_bytes());
        assert!(matches!(Segment::open(&bytes), Err(Error::Bounds)));
    }
}
