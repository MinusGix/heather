//! LSP JSON-RPC stdio framing, UTF-16 position conversion, and `file://` URIs.
use heather_syntax_v2::Span;
use serde_json::{Value, json};
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};

/// Read one `Content-Length`-framed JSON-RPC message. Returns `Ok(None)` on EOF.
pub fn read_message(reader: &mut impl BufRead) -> io::Result<Option<Value>> {
    let mut length: Option<usize> = None;
    let mut line = String::new();
    loop {
        line.clear();
        let n = reader.read_line(&mut line)?;
        if n == 0 {
            return Ok(None);
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            if length.is_some() {
                break;
            }
            continue;
        }
        if let Some((name, value)) = trimmed.split_once(':')
            && name.eq_ignore_ascii_case("content-length")
        {
            length = value.trim().parse::<usize>().ok();
        }
    }
    let Some(length) = length else {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "missing Content-Length"));
    };
    let mut body = vec![0u8; length];
    reader.read_exact(&mut body)?;
    serde_json::from_slice(&body)
        .map(Some)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
}

/// Write one `Content-Length`-framed JSON-RPC message and flush.
pub fn write_message(writer: &mut impl Write, message: &Value) -> io::Result<()> {
    let body = serde_json::to_vec(message)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    write!(writer, "Content-Length: {}\r\n\r\n", body.len())?;
    writer.write_all(&body)?;
    writer.flush()
}

pub fn floor_char_boundary(s: &str, mut idx: usize) -> usize {
    idx = idx.min(s.len());
    while idx > 0 && !s.is_char_boundary(idx) {
        idx -= 1;
    }
    idx
}

/// Convert a UTF-8 byte offset to an LSP UTF-16 `{ line, character }` position.
pub fn position(source: &str, byte: usize) -> Value {
    let offset = floor_char_boundary(source, byte);
    let before = &source[..offset];
    let line = before.bytes().filter(|&b| b == b'\n').count();
    let line_start = before.rfind('\n').map_or(0, |i| i + 1);
    let character: usize = before[line_start..].chars().map(char::len_utf16).sum();
    json!({ "line": line, "character": character })
}

/// Convert a half-open UTF-8 byte span to an LSP `{ start, end }` range.
pub fn range(source: &str, span: Span) -> Value {
    let start = span.start as usize;
    let end = (span.end as usize).max(start);
    json!({
        "start": position(source, start),
        "end": position(source, end),
    })
}

/// Convert an LSP UTF-16 `(line, character)` position to a UTF-8 byte offset.
pub fn byte_at(source: &str, target_line: u32, target_char: u32) -> usize {
    let mut line = 0u32;
    let mut offset = 0usize;
    for chunk in source.split_inclusive('\n') {
        if line == target_line {
            let content = chunk.strip_suffix('\n').unwrap_or(chunk);
            let content = content.strip_suffix('\r').unwrap_or(content);
            let mut utf16 = 0u32;
            for (idx, ch) in content.char_indices() {
                if utf16 >= target_char {
                    return offset + idx;
                }
                utf16 += ch.len_utf16() as u32;
            }
            return offset + content.len();
        }
        offset += chunk.len();
        line += 1;
    }
    source.len()
}

/// Decode a `file://` URI into a local filesystem path.
pub fn path_from_uri(uri: &str) -> Option<PathBuf> {
    let encoded = uri.strip_prefix("file://")?;
    let bytes = encoded.as_bytes();
    let mut decoded = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            let high = hex(bytes[i + 1])?;
            let low = hex(bytes[i + 2])?;
            decoded.push(high * 16 + low);
            i += 3;
        } else {
            decoded.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(decoded).ok().map(PathBuf::from)
}

/// Encode a filesystem path as a `file://` URI.
pub fn uri_from_path(path: &Path) -> String {
    let raw = path.to_string_lossy();
    let mut out = String::from("file://");
    for byte in raw.as_bytes() {
        match byte {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_' | b'.' | b'~' | b'/' => {
                out.push(*byte as char);
            }
            b => {
                use std::fmt::Write;
                let _ = write!(out, "%{b:02X}");
            }
        }
    }
    out
}

pub fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write;
        let _ = write!(out, "{b:02x}");
    }
    out
}

pub fn hex_decode_32(s: &str) -> Option<[u8; 32]> {
    if s.len() != 64 {
        return None;
    }
    let bytes = s.as_bytes();
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = hex(bytes[i * 2])? * 16 + hex(bytes[i * 2 + 1])?;
    }
    Some(out)
}

fn hex(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn positions_use_utf16_columns() {
        assert_eq!(position("a🙂b", 5), json!({ "line": 0, "character": 3 }));
        assert_eq!(position("x\nλy", 4), json!({ "line": 1, "character": 1 }));
    }

    #[test]
    fn lsp_positions_name_bytes() {
        let source = "a🙂b\nλx\n";
        assert_eq!(byte_at(source, 0, 3), 5);
        assert_eq!(byte_at(source, 1, 1), 9);
        assert_eq!(byte_at(source, 0, 99), 6);
        assert_eq!(byte_at(source, 9, 0), source.len());
    }

    #[test]
    fn file_uris_roundtrip_spaces_and_unicode() {
        let path = PathBuf::from("/tmp/a b/λ.hthr");
        let uri = uri_from_path(&path);
        assert_eq!(uri, "file:///tmp/a%20b/%CE%BB.hthr");
        assert_eq!(path_from_uri(&uri), Some(path));
    }
}
