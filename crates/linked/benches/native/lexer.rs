//! Compare the same work, including value readers, token construction and drop.
//! The installed scanner stays unset so lex_while is the Rust reference.
use std::cell::Cell;
use std::hint::black_box;
use std::time::Instant;

use heather_linked::{owned, scanner};
use heather_syntax::lexer::{self, ScannedLexer, Tok};

const LINKED: ScannedLexer = ScannedLexer {
    scan: scanner::token,
    literal: Some(scanner::literal),
    numeral: Some(owned::lex_numeral),
    slot: Some(owned::lex_slot),
    name: Some(owned::lex_name),
};

const KEEP: usize = 8;

fn prefix(src: &str, reader: Option<ScannedLexer>) -> (Vec<Tok>, bool) {
    let mut seen = 0;
    let keep = |_: &Tok| { seen += 1; seen <= KEEP };
    match reader {
        Some(r) => r.lex_while_report(src, keep),
        None => (lexer::lex_while(src, keep), false),
    }
}

pub fn full(files: &[String], linked: bool) {
    for src in files {
        let result = if linked { LINKED.lex(src).0 } else { lexer::lex_rust(src) };
        drop(black_box(result));
    }
}

#[derive(Clone, Copy, Default)]
struct Scratch {
    calls: usize,
    heap_calls: usize,
    total_words: usize,
    peak_words: usize,
}

thread_local! {
    static SCRATCH: Cell<Scratch> = Cell::new(Scratch::default());
}

// Count slice lengths outside timing. Numerals use an eight-word local
// buffer when possible. The quoted reader borrows one word per body byte.
fn request(words: usize, heap: bool) {
    SCRATCH.with(|c| {
        let mut s = c.get();
        s.calls += 1;
        s.heap_calls += usize::from(heap && words != 0);
        s.total_words += words;
        s.peak_words = s.peak_words.max(words);
        c.set(s);
    });
}

const OBSERVE: ScannedLexer = ScannedLexer {
    numeral: Some(|out, src| {
        request(out.len(), out.len() > 8);
        owned::lex_numeral(out, src)
    }),
    literal: Some(|src, code| {
        request(src.len() - 2 - usize::from(src.starts_with('b')), true);
        scanner::literal(src, code)
    }),
    ..LINKED
};

fn compare(files: &[String], early: bool) -> usize {
    SCRATCH.with(|c| c.set(Scratch::default()));
    let mut tokens = 0;
    let mut fallbacks = 0;
    let mut errors = 0;
    for (i, src) in files.iter().enumerate() {
        let (ours, theirs, cut) = if early {
            let (ours, cut) = prefix(src, Some(OBSERVE));
            (ours, prefix(src, None).0, cut)
        } else {
            let (ours, cut) = OBSERVE.lex(src);
            match (ours, lexer::lex_rust(src)) {
                (Ok(a), Ok(b)) => (a, b, cut),
                (Err(a), Err(b)) => {
                    assert_eq!((a.span, a.msg), (b.span, b.msg), "source {i}");
                    errors += 1;
                    fallbacks += usize::from(!cut);
                    continue;
                }
                _ => panic!("different lexer verdicts on source {i}"),
            }
        };
        assert_eq!(ours.len(), theirs.len(), "source {i}");
        for (a, b) in ours.iter().zip(&theirs) {
            assert_eq!((a.span, &a.kind), (b.span, &b.kind), "source {i}");
        }
        tokens += ours.len();
        fallbacks += usize::from(!cut);
    }
    let s = SCRATCH.with(Cell::get);
    if !early {
        print!("errors={errors} ");
    }
    println!("tokens_including_eof={tokens} fallbacks={fallbacks} scratch_calls={} heap_calls={} scratch_bytes={} peak_bytes={}",
        s.calls, s.heap_calls, s.total_words * 8, s.peak_words * 8);
    tokens
}

pub fn run(quick: bool, count: bool) {
    assert!(!lexer::scanner_installed());
    let files = crate::corpus();
    let bytes = files.iter().map(String::len).sum::<usize>();
    assert!(bytes > 0);
    let rounds = if quick { 2 } else { 10 };
    println!("files={} bytes={bytes} rounds={rounds} keep={KEEP}", files.len());
    let mut tokens = 0;
    for early in [false, true] {
        println!("{}", if early { "prefix" } else { "full" });
        let produced = compare(&files, early);
        if !early {
            tokens = produced;
        }
        let passes = if early && !quick { 32 } else { 1 };
        let mut samples = [Vec::new(), Vec::new()];
        for round in 0..rounds {
            // Alternate the first runner. Round zero follows the untimed comparison.
            for linked in [round % 2 == 1, round % 2 == 0] {
                let start = Instant::now();
                if early {
                    for _ in 0..passes {
                        for src in &files {
                            black_box(prefix(src, linked.then_some(LINKED)));
                        }
                    }
                } else {
                    full(&files, linked);
                }
                samples[linked as usize].push(start.elapsed().as_secs_f64() / f64::from(passes));
            }
        }
        for (name, times) in ["rust", "linked"].into_iter().zip(&mut samples) {
            times.sort_by(f64::total_cmp);
            let median = (times[rounds / 2 - 1] + times[rounds / 2]) / 2.0;
            print!("{name} min_ms={:.3} median_ms={:.3} max_ms={:.3}", times[0]*1e3, median*1e3, times[rounds-1]*1e3);
            if !early {
                print!(" MB/s={:.2}", bytes as f64 / median / 1e6);
            }
            println!();
        }
    }
    if count && crate::callgrind::available() {
        let work = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/bench-native");
        std::fs::create_dir_all(&work).unwrap();
        let total = |case| crate::callgrind::run(case, 0, &[], &work).expect("callgrind").total;
        let reading = total("corpus");
        for case in ["lexer-rust", "lexer-linked"] {
            let work = (total(case) - reading) as f64;
            println!("{case} instructions/byte={:.2} instructions/token={:.2}", work / bytes as f64, work / tokens as f64);
        }
    } else if count {
        println!("instructions/byte unavailable (no valgrind)");
    }
}
