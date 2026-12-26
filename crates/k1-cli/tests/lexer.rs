//! The lexer in Heather (`lib/heather/syntax`) beside the one that everyone uses, `heather_syntax_v2::lex`.
//! That it cuts a text as its table says is proved there. That the table says what the Rust lexer does can only be compared.
use heather_syntax_v2::lex;
use std::{fs, os::unix::process::CommandExt, path::{Path, PathBuf}, process::{Command, Output}};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

/// What the Rust lexer calls the kind of each rule, in the order of `Automaton::rules`. `-` is nothing there: space, the end
/// of a line and a comment. The last one is for a character that no rule has.
const KINDS: &str = "Import Pub Fn Theorem Axiom Inductive Coinductive Mutual Struct Namespace Implicit Inst Mut Let Const Var Return For While If Else \
    Match Corec By Where Sort Hole Str Str Invalid Format FormatStart Invalid Ident Ident Nat Nat Nat Nat Nat Nat Invalid Invalid LParen RParen LBrace \
    LBracket RBracket LAngle RAngle Dot Comma Semi Colon Scope Question At Pipe Define Assign Arrow LeftArrow FatArrow Turnstile Eq Ne Lt Le Gt Ge Approx \
    Divides Not Conj Disj Iff Exists Squash Bang And Or Plus Minus Star Slash Percent Concat Then Compose - - - RBrace FormatEnd FormatMiddle Invalid Invalid";

/// For each file that it is given, the number of pieces and then the pieces, as 8 bytes each.
const CALLER: &str = r#"
#include <stdio.h>
#include <stdlib.h>
#include "lexer.h"
int main(int count, char **names) {
    for (int i = 1; i < count; i++) {
        FILE *f = fopen(names[i], "rb");
        if (!f || fseek(f, 0, SEEK_END)) return 1;
        uint64_t n = (uint64_t)ftell(f);
        rewind(f);
        uint8_t *text = malloc(n + 1);
        uint64_t *out = calloc(n + 1, 8);
        if (!text || !out || fread(text, 1, n, f) != n) return 1;
        fclose(f);
        lex(text, n, n, out, n + 1);
        if (out[n] == 0) return 2;
        fwrite(&(uint64_t){out[n] - 1}, 8, 1, stdout);
        fwrite(out, 8, out[n] - 1, stdout);
        free(text);
        free(out);
    }
    return 0;
}
"#;

struct Place(PathBuf);

impl Place {
    fn new(test: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("heather-lexer-{}-{test}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        Self(dir)
    }
    fn run(&self, program: impl AsRef<Path>, args: &[String]) -> Output {
        let out = Command::new(program.as_ref()).args(args).current_dir(&self.0).output().unwrap();
        assert!(out.status.success(), "{:?} {args:?}: {}\n{}", program.as_ref(), out.status, String::from_utf8_lossy(&out.stderr));
        out
    }
    fn build(&self, args: &[&str]) {
        let (library, cache) = (format!("{ROOT}/lib"), format!("{ROOT}/target/k1-cache"));
        let args = [&["build"], args, &["--root", &library, "--cache", &cache]].concat();
        self.run(env!("CARGO_BIN_EXE_heather"), &args.iter().map(|a| a.to_string()).collect::<Vec<_>>());
    }
}
impl Drop for Place { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }

/// Every file of Heather in the repository that isn't empty.
fn files() -> Vec<String> {
    let out = Command::new("git").args(["ls-files", "-z", "*.hthr"]).current_dir(ROOT).output().unwrap();
    let files: Vec<_> = String::from_utf8(out.stdout).unwrap().split_terminator('\0').map(|f| format!("{ROOT}/{f}")).filter(|f| fs::metadata(f).is_ok_and(|m| m.len() > 0)).collect();
    assert!(files.len() > 1000, "git knows only {} files", files.len());
    files
}

/// Pieces of tokens, put together in any way. Most of these texts have a mistake in every line.
fn random_texts() -> Vec<String> {
    const PARTS: [&str; 62] = ["b'", "'", "a", "b", "e", "u", "x", "0", "1", "9", "0x", "0b", "0o", "_", ".", "+", "-", "{", "}", "{{", "}}", "f\"", "\"", "b\"", "\\", "\n", "\r", " ", "//", "λ", "²",
        "ᵀ", "\\u{41}", "'a'", "'\\n'", "'\\u{d7ff}'", "'\\u{d800}'", ":", "=", "g", "8", "p", "/", "→", "\u{85}", "∀", "fn", "import", "where", "|", "&", "\0", "\t", "'\\x4f'", "&&", ">", "<", "7", "3", "D", "F", "f\"{"];
    let mut x: u64 = 88172645463325252;
    let mut next = |below: usize| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; (x >> 13) as usize % below };
    (0..1000).map(|_| { let n = 100 + next(2000); (0..n).map(|_| PARTS[next(PARTS.len())]).collect() }).collect()
}

#[test]
fn it_reads_what_the_rust_lexer_reads() {
    let at = Place::new("same");
    at.build(&[&format!("{ROOT}/lib/heather/syntax/compiled.hthr"), "--export", "lex", "--obj", "lexer.o", "--header", "lexer.h"]);
    fs::write(at.0.join("caller.c"), CALLER).unwrap();
    at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "-O2", "caller.c", "lexer.o", "-o", "caller"].map(String::from));

    // Each character of Unicode alone, and in a name.
    let characters: String = (1..0x110000).filter_map(char::from_u32).flat_map(|c| ['a', c, ' ', c, '\n']).collect();
    let mut inputs = files();
    for (i, text) in random_texts().into_iter().chain([characters]).enumerate() {
        fs::write(at.0.join(i.to_string()), text).unwrap();
        inputs.push(at.0.join(i.to_string()).to_str().unwrap().to_owned());
    }

    let kinds: Vec<_> = KINDS.split_whitespace().collect();
    for inputs in inputs.chunks(200) {
        let out = at.run(at.0.join("caller"), inputs).stdout;
        let mut words = out.as_chunks::<8>().0.iter().map(|w| u64::from_le_bytes(*w));
        for input in inputs {
            let text = fs::read_to_string(input).unwrap();
            let count = words.next().unwrap() as usize;
            let pieces: Vec<_> = words.by_ref().take(count).map(|w| (kinds[(w & 0xff) as usize], (w >> 8) as usize)).collect();
            let ends = pieces.iter().skip(1).map(|p| p.1).chain([text.len()]);
            let ours: Vec<_> = pieces.iter().zip(ends).filter(|(p, _)| p.0 != "-").map(|(p, end)| (p.0.to_owned(), p.1, end)).collect();
            let theirs: Vec<_> = lex(&text).iter().map(|t| (format!("{:?}", t.kind), t.span.start as usize, t.span.end as usize)).filter(|t| t.0 != "Eof").collect();
            let first = ours.iter().zip(&theirs).position(|(a, b)| a != b).unwrap_or(ours.len().min(theirs.len()));
            assert!(ours == theirs, "{input}: ours {:?}, Rust's {:?}", ours.get(first), theirs.get(first));
        }
        assert!(words.next().is_none());
    }
}

/// `hlex FILE` is a program without C.
#[test]
fn hlex_counts_tokens() {
    let at = Place::new("hlex");
    at.build(&[&format!("{ROOT}/examples/world/hlex.hthr"), "--out", "hlex"]);
    let run = |args: &[&str]| {
        let out = Command::new(at.0.join("hlex")).arg0("hlex").args(args).current_dir(&at.0).output().unwrap();
        (out.status.code(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
    };
    for file in ["std/std.hthr", "std/data/list/list.hthr", "heather/syntax/token.hthr"].map(|f| format!("{ROOT}/lib/{f}")) {
        let count = lex(&fs::read_to_string(&file).unwrap()).len() - 1;
        assert_eq!(run(&[&file]), (Some(0), format!("{count}\n"), String::new()), "{file}");
    }
    assert_eq!(run(&[]), (Some(2), String::new(), "usage: hlex FILE\n".into()));
    assert_eq!(run(&["a", "b"]), (Some(2), String::new(), "usage: hlex FILE\n".into()));
    assert_eq!(run(&["none"]), (Some(2), String::new(), "hlex: no such file\n".into()));
    fs::write(at.0.join("empty"), "").unwrap();
    assert_eq!(run(&["empty"]), (Some(0), "0\n".into(), String::new()));
    let no_nl = "let x := 1;\nfn f(a: u64) → u64 { a + x }";
    fs::write(at.0.join("no_nl"), no_nl).unwrap();
    assert_eq!(run(&["no_nl"]), (Some(0), format!("{}\n", lex(no_nl).len() - 1), String::new()));
    fs::write(at.0.join("deep"), "f\"{".repeat(65)).unwrap();
    assert_eq!(run(&["deep"]), (Some(2), String::new(), "hlex: a line has more than 64 values and braces inside each other\n".into()));
}

/// The numbers of the automaton are made by a script, and so is the list of letters for the Rust lexer. The kernel checks
/// the automaton against the table, so for that one this is only about who has to run it.
#[test]
fn the_automaton_and_the_letters_are_up_to_date() {
    let out = Command::new(format!("{ROOT}/scripts/lexer-table")).arg("--check").output().unwrap();
    assert!(out.status.success(), "{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
}
