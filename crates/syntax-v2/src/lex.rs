use crate::{Node, Span, unicode_17::{is_letter, is_numeral, is_white}};

pub type Token = Node<Kind>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Ident, Nat, Str, Hole, Sort,
    /// `f"…"` without a value, or its pieces: `f"…{`, `}…{` and `}…"`.
    Format, FormatStart, FormatMiddle, FormatEnd,
    Import, Pub, Fn, Theorem, Axiom, Inductive, Coinductive, Mutual,
    Implicit, Inst, Mut, Let, Const, Var, Return, For, While,
    If, Else, Match, Corec, By, Namespace, Struct, Where,
    LParen, RParen, LBrace, RBrace, LBracket, RBracket,
    Dot, Comma, Semi, Colon, Scope, Question, At, Pipe,
    Assign, Define, FatArrow, Arrow, Iff, Or, And, Disj, Conj, Eq, Ne, Lt, Le, Gt, Ge,
    Concat, Approx, Divides, Then, Compose, LAngle, RAngle, Plus, Minus, Star, Slash, Percent, Bang, Not, Turnstile, Squash, Exists, LeftArrow,
    Invalid, Eof,
}

use Kind::*;

fn word(text: &str) -> Kind {
    match text {
        "_" => Hole, "Sort" => Sort,
        "import" => Import, "pub" => Pub, "fn" => Fn,
        "theorem" => Theorem, "axiom" => Axiom,
        "inductive" => Inductive, "coinductive" => Coinductive,
        "mutual" => Mutual, "implicit" => Implicit, "inst" => Inst,
        "mut" => Mut, "let" => Let, "const" => Const, "var" => Var,
        "return" => Return, "for" => For, "while" => While,
        "if" => If, "else" => Else, "match" => Match, "corec" => Corec,
        "namespace" => Namespace, "by" => By, "struct" => Struct, "where" => Where,
        _ => Ident,
    }
}

fn take(chars: &mut std::str::Chars<'_>, c: char) -> bool {
    chars.as_str().starts_with(c) && chars.next().is_some()
}

// Validate a single scalar or escape without consuming a following declaration.
fn character(chars: &mut std::str::Chars<'_>) -> bool {
    let mut rest = chars.clone();
    match rest.next() {
        Some('\\') => match rest.next() {
            Some('n' | 'r' | 't' | '0' | '\\' | '\'' | '"') => {}
            Some('x') if (0..2).all(|_| rest.next().is_some_and(|c| c.is_ascii_hexdigit())) => {}
            Some('u') if take(&mut rest, '{') => {
                let mut code = 0;
                for i in 0..=6 {
                    match rest.next() {
                        Some('}') if i > 0 => break,
                        Some(c) if i < 6 && c.is_ascii_hexdigit() => code = code * 16 + c.to_digit(16).unwrap(),
                        _ => return false,
                    }
                }
                if char::from_u32(code).is_none() { return false; }
            }
            _ => return false,
        },
        None | Some('\n' | '\r' | '\'' | '\0') => return false,
        _ => {}
    }
    if !take(&mut rest, '\'') { return false; }
    *chars = rest;
    true
}

/// The next character of a text. It has to end on the line that it begins on.
fn on_line(chars: &mut std::str::Chars<'_>) -> Option<char> {
    if chars.as_str().starts_with(['\n', '\r']) { None } else { chars.next() }
}

fn string(chars: &mut std::str::Chars<'_>) -> Kind {
    let mut escaped = false;
    loop {
        match on_line(chars) {
            None => break Invalid,
            Some('"') if !escaped => break Str,
            Some(c) => escaped = !escaped && c == '\\',
        }
    }
}

/// A piece of `f"…"`, up to a value or up to the end. Two braces stand for one. The parser
/// refuses a `}` that is alone.
fn piece(chars: &mut std::str::Chars<'_>, value: Kind, end: Kind) -> Kind {
    let mut escaped = false;
    loop {
        match on_line(chars) {
            None => break Invalid,
            Some('"') if !escaped => break end,
            Some('{') if !take(chars, '{') => break value,
            Some(c) => escaped = !escaped && c == '\\',
        }
    }
}

/// Whether a name can go on with this. `Aᵀ` is the transpose of `A`, and not a name.
pub fn in_name(c: char) -> bool { is_letter(c) && c != 'ᵀ' || is_numeral(c) || matches!(c, '_' | '\'') }

/// How far a name goes on.
fn name(rest: &str) -> usize {
    let mut i = 0;
    while let Some(&byte) = rest.as_bytes().get(i) {
        if byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'\'') {
            i += 1;
        } else if byte.is_ascii() {
            break;
        } else {
            let ch = rest[i..].chars().next().unwrap();
            if !in_name(ch) { break; }
            i += ch.len_utf8();
        }
    }
    i
}

/// The longest number at the start of this. Digits, letters and `_` that go on further than any
/// number, such as `1__2` or `0x1g`, stay together as something that isn't one.
fn number(text: &[u8]) -> (Kind, usize) {
    let is = |i: usize, set: &[u8]| text.get(i).is_some_and(|b| set.contains(b));
    let digit = |i: usize, radix| text.get(i).is_some_and(|&b| (b as char).is_digit(radix));
    // Where digits with single `_` between them end.
    let digits = |mut i: usize, radix| {
        while digit(i, radix) { i += 1 + usize::from(is(i + 1, b"_") && digit(i + 2, radix)); }
        i
    };
    let plain = |mut i: usize| { while digit(i, 10) { i += 1; } i };
    let (radix, start) = match text {
        [b'0', b'x' | b'X', ..] => (16, 2),
        [b'0', b'o' | b'O', ..] => (8, 2),
        [b'0', b'b' | b'B', ..] => (2, 2),
        _ => (10, 0),
    };
    let mut end = digits(start, radix);
    if end > start {
        if is(end, b"ui") && digit(end + 1, 10) {
            end = plain(end + 1);
        } else if matches!(radix, 10 | 16) {
            if is(end, b".") && digit(end + 1, 10) { end = digits(end + 1, radix); }
            let power = end + 1 + usize::from(is(end + 1, b"+-"));
            if is(end, if radix == 10 { b"eE" } else { b"pP" }) && digit(power, 10) { end = plain(power); }
        }
    }
    let mut run = start;
    while text.get(run).is_some_and(|b| b.is_ascii_digit() || *b == b'_' || radix != 10 && b.is_ascii_alphabetic()) { run += 1; }
    if end > start && end >= run { (Nat, end) } else { (Invalid, run) }
}

/// Skips whitespace and line comments. Invalid input stays in the token
/// stream so ordinary declaration recovery also handles lexical errors.
/// Sources must fit in a u32 byte offset.
pub fn lex(source: &str) -> Vec<Token> {
    assert!(u32::try_from(source.len()).is_ok(), "source exceeds 4 GiB - 1");
    // Cap speculative allocation for long comments and literals.
    const INITIAL_CAP: usize = 1 << 19;
    let mut tokens = Vec::with_capacity((source.len() / 5 * 3).min(INITIAL_CAP) + 1);
    let mut chars = source.chars();
    let offset = |rest: &str| (source.len() - rest.len()) as u32;
    // The values of `f"…"` around this place, with how many braces are open in each. A value
    // ends with its line, so a missing `}` doesn't change how the next line reads.
    let mut values: Vec<u32> = vec![];
    while let Some(c) = chars.next() {
        let start = offset(chars.as_str()) - c.len_utf8() as u32;
        if let Some(open) = values.last_mut() {
            match c {
                '{' => *open += 1,
                '}' if *open > 0 => *open -= 1,
                '}' => {
                    let kind = piece(&mut chars, FormatMiddle, FormatEnd);
                    if kind != FormatMiddle { values.pop(); }
                    tokens.push(Token { span: Span { start, end: offset(chars.as_str()) }, kind });
                    continue
                }
                '\n' | '\r' => values.clear(),
                _ => {}
            }
        }
        let kind = match c {
            ' ' | '\n' | '\t' | '\r' => continue,
            '(' => LParen, ')' => RParen, '{' => LBrace, '}' => RBrace,
            '[' => LBracket, ']' => RBracket, '.' => Dot, ',' => Comma,
            c if is_white(c) => continue,
            '/' if chars.as_str().starts_with('/') => {
                while on_line(&mut chars).is_some() {}
                continue;
            }
            // `b'` is a name too, and `b'a'c` is one that is longer than `b'a'`.
            'b' if chars.as_str().starts_with('\'') && {
                let mut literal = chars.clone();
                literal.next();
                let valid = character(&mut literal) && name(chars.as_str()) <= chars.as_str().len() - literal.as_str().len();
                if valid { chars = literal; }
                valid
            } => Str,
            'b' if take(&mut chars, '"') => string(&mut chars),
            'f' if take(&mut chars, '"') => {
                let kind = piece(&mut chars, FormatStart, Format);
                if kind == FormatStart { values.push(0); }
                kind
            }
            // `Aᵀ` is the transpose of `A`, and not a name.
            c if c != 'ᵀ' && is_letter(c) || c == '_' => {
                chars = chars.as_str()[name(chars.as_str())..].chars();
                word(&source[start as usize..offset(chars.as_str()) as usize])
            }
            '0'..='9' => {
                let (kind, end) = number(&source.as_bytes()[start as usize..]);
                chars = source[start as usize + end..].chars();
                kind
            }
            '\'' if character(&mut chars) => Str,
            '"' => string(&mut chars),
            ':' if take(&mut chars, '=') => Define,
            ':' if take(&mut chars, ':') => Scope,
            '-' if take(&mut chars, '>') => Arrow,
            '=' if take(&mut chars, '>') => FatArrow,
            '=' if take(&mut chars, '=') => Eq,
            '!' if take(&mut chars, '=') => Ne,
            '<' if take(&mut chars, '=') => Le,
            '>' if take(&mut chars, '=') => Ge,
            '|' if take(&mut chars, '|') => Or,
            '&' if take(&mut chars, '&') => And,
            '+' if take(&mut chars, '+') => Concat,
            '≫' => Then, '∘' => Compose, '≈' => Approx, '∣' => Divides, '⟨' => LAngle, '⟩' => RAngle,
            '←' => LeftArrow, '∃' => Exists, '¬' => Not, '⊢' => Turnstile, '∥' => Squash,
            '⊥' => Ident,
            '→' => Arrow, '↔' => Iff, '∨' => Disj, '∧' => Conj,
            '≠' => Ne, '≤' => Le, '≥' => Ge,
            ';' => Semi, ':' => Colon, '?' => Question, '@' => At, '|' => Pipe,
            '=' => Assign, '<' => Lt, '>' => Gt, '+' => Plus, '-' => Minus,
            '*' => Star, '/' => Slash, '%' => Percent, '!' => Bang,
            _ => Invalid,
        };
        // Once a large file fills the initial allocation, estimate the
        // remaining tokens from the density seen so far. Long comments and
        // literals alone never trigger this reservation.
        if tokens.len() == INITIAL_CAP + 1 && tokens.len() == tokens.capacity() {
            let consumed = source.len() - chars.as_str().len();
            let estimate = chars.as_str().len().saturating_mul(tokens.len()) / consumed;
            tokens.reserve((estimate + estimate / 8).min(1 << 21));
        }
        tokens.push(Node { kind, span: Span { start, end: offset(chars.as_str()) } });
    }
    let end = source.len() as u32;
    tokens.push(Node { kind: Eof, span: Span { start: end, end } });
    tokens
}
