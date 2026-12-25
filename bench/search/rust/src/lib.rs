//! A line with a word in it, or with a pattern, as rg finds them: with `memchr` and `regex`.
use memchr::{memchr, memmem::Finder, memrchr};
use regex::bytes::{Regex, RegexBuilder};
use std::{slice, sync::OnceLock};

#[repr(C)]
pub struct Line { start: usize, stop: usize }

static WORD: OnceLock<Finder<'static>> = OnceLock::new();
static PATTERN: OnceLock<Regex> = OnceLock::new();

#[no_mangle]
unsafe extern "C" fn rust_word_is(word: *const u8, m: usize) { let _ = WORD.set(Finder::new(slice::from_raw_parts(word, m)).into_owned()); }

/// With `^` and `$` at each line, and only ASCII letters, as `rg --no-unicode`.
#[no_mangle]
unsafe extern "C" fn rust_regex_is(pattern: *const u8, m: usize) {
    let pattern = std::str::from_utf8(slice::from_raw_parts(pattern, m)).unwrap();
    let _ = PATTERN.set(RegexBuilder::new(pattern).unicode(false).multi_line(true).build().unwrap());
}

fn around(text: &[u8], from: usize, at: Option<usize>, line: &mut Line) -> bool {
    let Some(at) = at else { return false };
    line.start = memrchr(b'\n', &text[from..at]).map_or(from, |i| from + i + 1);
    line.stop = memchr(b'\n', &text[at..]).map_or(text.len(), |i| at + i + 1);
    true
}

#[no_mangle]
unsafe extern "C" fn rust_word(text: *const u8, n: usize, from: usize, line: *mut Line) -> bool {
    let text = slice::from_raw_parts(text, n);
    around(text, from, WORD.get().unwrap().find(&text[from..]).map(|i| from + i), &mut *line)
}

#[no_mangle]
unsafe extern "C" fn rust_regex(text: *const u8, n: usize, from: usize, line: *mut Line) -> bool {
    let text = slice::from_raw_parts(text, n);
    around(text, from, PATTERN.get().unwrap().find_at(text, from).map(|m| m.start()), &mut *line)
}
