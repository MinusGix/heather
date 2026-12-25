// The compiled lexer from Heather and the Rust one, in turns, on one text. scripts/lexer-race compiles and runs this.
#![allow(dead_code)]
use std::{arch::x86_64::{_mm_lfence, _rdtsc}, env, fs, hint::black_box, time::Instant};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span { pub start: u32, pub end: u32 }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Node<K> { pub span: Span, pub kind: K }
#[path = "../../crates/syntax-v2/src/lex.rs"]
mod rust;
#[path = "../../crates/syntax-v2/src/unicode_17.rs"]
mod unicode_17;

#[repr(C)]
struct Lexed { items: *mut u64, length: u64 }
unsafe extern "C" { fn lex(text: *const u8, text_length: u64, n: u64, out: *mut u64, out_length: u64) -> Lexed; }

/// The number of pieces, with space, comments and the ends of lines.
fn ours(text: &[u8], out: &mut [u64]) -> u64 {
    let n = text.len() as u64;
    // SAFETY: both point to as many items as the second number says, and nothing else has them.
    unsafe { lex(text.as_ptr(), n, n, out.as_mut_ptr(), n + 1); }
    out[text.len()] - 1
}

fn ticks() -> u64 { unsafe { _mm_lfence(); let t = _rdtsc(); _mm_lfence(); t } }

/// Ticks for a cycle: a chain of additions takes one cycle for each. With a number in place of `by`, new processors
/// would add several at once.
fn ticks_a_cycle() -> f64 {
    let mut best = f64::MAX;
    for _ in 0..20 {
        let (from, mut x, by) = (ticks(), 1u64, black_box(3u64));
        for _ in 0..10_000 { unsafe { std::arch::asm!(".rept 64", "add {0}, {1}", ".endr", inout(reg) x, in(reg) by); } }
        black_box(x);
        best = best.min((ticks() - from) as f64 / 640_000.0);
    }
    best
}

fn middle(mut xs: Vec<f64>) -> f64 { xs.sort_by(f64::total_cmp); xs[xs.len() / 2] }

fn main() {
    let text = fs::read_to_string(env::args().nth(1).unwrap()).unwrap();
    let mut out = vec![0u64; text.len() + 1];
    // Once before, so that all of the memory is there.
    let (pieces, tokens) = (ours(text.as_bytes(), &mut out), rust::lex(&text).len() - 1);
    let blank = out[..pieces as usize].iter().filter(|w| (89..=91).contains(&(**w & 0xff))).count();
    assert_eq!(pieces as usize - blank, tokens);
    println!("{} bytes, {pieces} pieces, {tokens} of them tokens", text.len());
    let (mut a, mut b, mut seconds) = (vec![], vec![], vec![]);
    for _ in 0..15 {
        let cycle = ticks_a_cycle();
        let (clock, from) = (Instant::now(), ticks());
        black_box(ours(black_box(text.as_bytes()), &mut out));
        let mid = ticks();
        seconds.push(clock.elapsed().as_secs_f64());
        black_box(rust::lex(black_box(&text)));
        let end = ticks();
        a.push((mid - from) as f64 / text.len() as f64 / cycle);
        b.push((end - mid) as f64 / text.len() as f64 / cycle);
    }
    let speed = text.len() as f64 / middle(seconds) / 1e6;
    println!("Heather {:.1} cycles a byte ({speed:.0} MB a second), Rust {:.1}", middle(a), middle(b));
}
