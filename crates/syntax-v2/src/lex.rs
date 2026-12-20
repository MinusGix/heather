use crate::{Node, Span};

pub type Token = Node<Kind>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Ident, Nat, Str, Hole, Sort,
    Import, Pub, Fn, Theorem, Axiom, Inductive, Coinductive, Mutual,
    Implicit, Inst, Mut, Let, Const, Var, Return, For, While,
    If, Else, Match, Corec, By, Namespace, Struct, Where,
    LParen, RParen, LBrace, RBrace, LBracket, RBracket,
    Dot, Comma, Semi, Colon, Scope, Question, At, Pipe,
    Assign, Define, FatArrow, Arrow, Iff, Or, And, Eq, Ne, Lt, Le, Gt, Ge,
    Concat, Approx, LAngle, RAngle, Plus, Minus, Star, Slash, Percent, Bang, Not, Turnstile, Squash, Exists, LeftArrow,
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

/// Skips whitespace and line comments. Invalid input stays in the token
/// stream so ordinary declaration recovery also handles lexical errors.
/// Sources must fit in a u32 byte offset.
pub fn lex(source: &str) -> Vec<Token> {
    assert!(u32::try_from(source.len()).is_ok(), "source exceeds 4 GiB - 1");
    // Cap speculative allocation for long comments and literals.
    let mut tokens = Vec::with_capacity((source.len() / 2).min(1 << 18) + 1);
    let mut chars = source.chars();
    let offset = |rest: &str| (source.len() - rest.len()) as u32;
    while let Some(c) = chars.next() {
        let start = offset(chars.as_str()) - c.len_utf8() as u32;
        let kind = match c {
            c if c.is_whitespace() => continue,
            '/' if chars.as_str().starts_with('/') => {
                for ch in chars.by_ref() {
                    if matches!(ch, '\n' | '\r') { break; }
                }
                continue;
            }
            c if c.is_alphabetic() || c == '_' => {
                chars = chars.as_str().trim_start_matches(|c: char| {
                    c.is_alphanumeric() || c == '_' || c == '\''
                }).chars();
                word(&source[start as usize..offset(chars.as_str()) as usize])
            }
            '0'..='9' => {
                let radix = match (c, chars.as_str().as_bytes().first()) {
                    ('0', Some(b'x' | b'X')) => 16,
                    ('0', Some(b'b' | b'B')) => 2,
                    ('0', Some(b'o' | b'O')) => 8,
                    _ => 10,
                };
                if radix != 10 { chars.next(); }
                // A separator needs a digit on both sides. Keep malformed
                // prefixed literals together for declaration recovery.
                let mut digit = radix == 10;
                let mut valid = true;
                while let Some(&b) = chars.as_str().as_bytes().first() {
                    if b == b'_' {
                        valid &= digit;
                        digit = false;
                    } else if b.is_ascii_digit() || (radix != 10 && b.is_ascii_alphabetic()) {
                        valid &= (b as char).is_digit(radix);
                        digit = true;
                    } else { break; }
                    chars.next();
                }
                if valid && digit { Nat } else { Invalid }
            }
            '\'' if character(&mut chars) => Str,
            '"' => {
                let mut escaped = false;
                loop {
                    match chars.next() {
                        None | Some('\n' | '\r') => break Invalid,
                        Some('"') if !escaped => break Str,
                        Some(c) => escaped = !escaped && c == '\\',
                    }
                }
            }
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
            '≈' => Approx, '⟨' => LAngle, '⟩' => RAngle,
            '←' => LeftArrow, '∃' => Exists, '¬' => Not, '⊢' => Turnstile, '∥' => Squash,
            '→' => Arrow, '↔' => Iff, '∨' => Or, '∧' => And,
            '≠' => Ne, '≤' => Le, '≥' => Ge,
            '(' => LParen, ')' => RParen, '{' => LBrace, '}' => RBrace,
            '[' => LBracket, ']' => RBracket, '.' => Dot, ',' => Comma,
            ';' => Semi, ':' => Colon, '?' => Question, '@' => At, '|' => Pipe,
            '=' => Assign, '<' => Lt, '>' => Gt, '+' => Plus, '-' => Minus,
            '*' => Star, '/' => Slash, '%' => Percent, '!' => Bang,
            _ => Invalid,
        };
        tokens.push(Node { kind, span: Span { start, end: offset(chars.as_str()) } });
    }
    let end = source.len() as u32;
    tokens.push(Node { kind: Eof, span: Span { start: end, end } });
    tokens
}
