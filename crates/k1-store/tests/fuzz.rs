#![forbid(unsafe_code)]

use heather_k1_store::{Decl, Error, Segment, encode};
use std::io::{Cursor, ErrorKind};

const HEADER: usize = 24;
const ROW: usize = 32;
const SEED: u64 = 0x4b31_4442_cafe_1234;

fn hash(bytes: &[u8]) -> u64 {
    let mut h = 14695981039346656037u64;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(1099511628211);
    }
    h
}

fn decl(kind: u16, interface: &'static [u8], body: &'static [u8]) -> Decl<'static> {
    Decl {
        kind,
        flags: !kind,
        interface,
        body,
    }
}

fn fixtures() -> [Vec<Decl<'static>>; 5] {
    [
        vec![],
        vec![decl(1, b"x", b"abc")],
        vec![
            decl(2, b"first", b"first body"),
            decl(3, b"two", b"second body"),
            decl(4, b"last", b"third body"),
        ],
        vec![decl(0, b"metadata", b""), decl(1, b"T", b"value")],
        vec![
            decl(5, b"iface", b""),
            decl(6, b"", b""),
            decl(u16::MAX, b"", b"body"),
        ],
    ]
}

// Derive ranges from the input declarations independently of the wire offsets.
// Check every entry even after a lazy failure. Any panic fails the Rust test.
fn check_entries(bytes: &[u8], decls: &[Decl<'_>]) {
    let db = Segment::open(bytes).unwrap();
    assert_eq!(db.len(), decls.len());
    assert_eq!(db.is_empty(), decls.is_empty());
    for id in [db.len(), u32::MAX as usize, usize::MAX] {
        assert!(db.get(id).is_none());
    }
    let mut pos = HEADER + ROW * decls.len();
    for (id, d) in decls.iter().enumerate() {
        let e = db.get(id).unwrap();
        assert_eq!((e.kind, e.flags), (d.kind, d.flags));
        assert_eq!(e.content_hash(), (hash(d.interface), hash(d.body)));
        let body = pos + d.interface.len();
        let end = body + d.body.len();
        if &bytes[pos..body] == d.interface {
            assert_eq!(e.interface(), Ok(d.interface));
        } else {
            assert_eq!(e.interface(), Err(Error::Checksum));
        }
        if &bytes[body..end] == d.body {
            assert_eq!(e.body(), Ok(d.body));
            match e.body_ref().unwrap() {
                Some(r) => {
                    assert!(!d.body.is_empty());
                    assert_eq!(r.read(&mut Cursor::new(bytes)).unwrap(), d.body);
                }
                None => assert!(d.body.is_empty()),
            }
        } else {
            assert_eq!(e.body(), Err(Error::Checksum));
            assert!(matches!(e.body_ref(), Err(Error::Checksum)));
        }
        pos = end;
    }
    assert_eq!(pos, bytes.len());
}

fn rejected(bytes: &[u8], expected: Error) {
    assert_eq!(Segment::open(bytes).err(), Some(expected));
}

#[test]
fn exhaustive_mutations() {
    let mut cases = 0;
    for decls in fixtures() {
        let original = encode(&decls).unwrap();
        let len = original.len();
        let payload = HEADER + ROW * decls.len();
        check_entries(&original, &decls);
        for end in 0..len {
            rejected(
                &original[..end],
                if end < HEADER {
                    Error::Header
                } else {
                    Error::Bounds
                },
            );
            cases += 1;
        }
        let mut bytes = original.clone();
        let n = len as u64;
        let boundaries = [
            0,
            1,
            u32::MAX as u64,
            u64::MAX,
            n - 1,
            n,
            n + 1,
            usize::MAX as u64,
        ];
        for i in 0..len {
            let mut replace = |replacement: &[u8]| {
                let end = i + replacement.len();
                if end > len || original[i..end] == *replacement {
                    return;
                }
                bytes[i..end].copy_from_slice(replacement);
                // A replacement can straddle fields or leave its prefix unchanged.
                let first = (i..end).find(|&j| bytes[j] != original[j]).unwrap();
                match first {
                    0..8 => rejected(&bytes, Error::Header),
                    8..12 => assert!(Segment::open(&bytes).is_err()),
                    12..16 => rejected(&bytes, Error::Bounds),
                    _ if first < payload => rejected(&bytes, Error::Checksum),
                    _ => check_entries(&bytes, &decls),
                }
                bytes[i..end].copy_from_slice(&original[i..end]);
                cases += 1;
            };
            // Includes each individual bit flip and full byte inversion.
            for mask in 1..=u8::MAX {
                replace(&[original[i] ^ mask]);
            }
            for value in boundaries {
                let le = value.to_le_bytes();
                for width in [2, 4, 8] {
                    replace(&le[..width]);
                }
            }
        }
        bytes.extend(b"junk");
        rejected(&bytes, Error::Bounds);
        bytes[12..16].copy_from_slice(&((len + 4) as u32).to_le_bytes());
        rejected(&bytes, Error::Bounds);
        cases += 2;
    }
    eprintln!("{cases} malformed cases");
    assert!(cases >= 20_000);
}

fn reseal(bytes: &mut [u8], count: usize) {
    let sum = hash(&bytes[HEADER..HEADER + ROW * count]);
    bytes[16..HEADER].copy_from_slice(&sum.to_le_bytes());
}

#[test]
fn packed_ranges_and_lazy_hashes() {
    let decls = &fixtures()[2];
    let original = encode(decls).unwrap();
    let start = (HEADER + ROW * decls.len()) as u32;
    let second = start + 15;
    let len = original.len() as u32;
    // Recompute the checksum to exercise structural checks beyond the hash gate.
    for (row, field, value) in [
        (0, 0, start - 1),
        (0, 0, start + 1), // directory overlap, gap
        (0, 4, start - 1),
        (0, 4, second + 1), // reversed interface or body
        (0, 8, start + 4),
        (0, 8, second + 1), // reversed body, next interface overlap
        (1, 0, start),
        (1, 0, start + 5), // alias interface or body
        (1, 0, second - 1),
        (1, 0, second + 1),
        (2, 8, len - 1),
        (2, 8, len + 1),
        (2, 8, u32::MAX),
    ] {
        let mut bytes = original.clone();
        let i = HEADER + ROW * row + field;
        bytes[i..i + 4].copy_from_slice(&value.to_le_bytes());
        reseal(&mut bytes, decls.len());
        rejected(&bytes, Error::Bounds);
    }

    let mut bytes = original.clone();
    bytes[HEADER + ROW + 24] ^= 1;
    rejected(&bytes, Error::Checksum);
    reseal(&mut bytes, decls.len());
    let db = Segment::open(&bytes).unwrap();
    for (id, d) in decls.iter().enumerate() {
        let e = db.get(id).unwrap();
        assert_eq!(e.interface(), Ok(d.interface));
        if id == 1 {
            assert_eq!(e.body(), Err(Error::Checksum));
            assert!(matches!(e.body_ref(), Err(Error::Checksum)));
        } else {
            assert_eq!(e.body(), Ok(d.body));
        }
    }
    let pinned = Segment::open(&original)
        .unwrap()
        .get(1)
        .unwrap()
        .body_ref()
        .unwrap()
        .unwrap();
    let mut file = Cursor::new(original);
    let body = second as usize + decls[1].interface.len();
    file.get_mut()[body] ^= 1;
    assert_eq!(
        pinned.read(&mut file).unwrap_err().kind(),
        ErrorKind::InvalidData
    );
    file.get_mut().truncate(body);
    assert_eq!(
        pinned.read(&mut file).unwrap_err().kind(),
        ErrorKind::UnexpectedEof
    );
}

#[test]
fn seeded_round_trips() {
    let mut state = SEED;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state as usize
    };
    for case in 0..1024 {
        let data: [u8; 128] = std::array::from_fn(|_| next() as u8);
        let decls: Vec<_> = (0..next() % 9)
            .map(|_| Decl {
                kind: next() as u16,
                flags: next() as u16,
                interface: &data[..next() % 65],
                body: &data[64..64 + next() % 65],
            })
            .collect();
        let encoded = encode(&decls).unwrap();
        let mut storage = vec![0; case % 8];
        storage.extend_from_slice(&encoded);
        let bytes = &storage[case % 8..];
        assert!(
            bytes[HEADER + ROW * decls.len()..].iter().copied().eq(decls
                .iter()
                .flat_map(|d| d.interface.iter().chain(d.body))
                .copied())
        );
        check_entries(bytes, &decls);
    }
}
