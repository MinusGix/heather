//! The formatter's invariants, and the rules it is sure about.
//!
//! Two categories, kept visibly apart because they are guaranteed differently.
//! *Safety* is mechanical: the token stream and the line structure must survive
//! formatting, checked over the whole repository corpus, and that is what makes
//! a whole-library reformat something anyone can approve. *Taste* is not
//! mechanical — `⟨a |⟩` and `⟨a | ⟩` lex identically — so each spacing rule
//! needs a case that says what it should look like.

use heather_syntax::fmt::format_source;
use heather_syntax::lexer::{lex, TokKind};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

fn repo_root() -> PathBuf {
    PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
}

fn corpus() -> Vec<PathBuf> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else { return };
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                walk(&p, out);
            } else if p.extension().is_some_and(|x| x == "hthr") {
                out.push(p);
            }
        }
    }
    let root = repo_root();
    let mut files = Vec::new();
    walk(&root.join("lib"), &mut files);
    walk(&root.join("examples"), &mut files);
    walk(&root.join("crates"), &mut files);
    files.sort();
    assert!(!files.is_empty(), "no .hthr corpus found");
    files
}

fn par_for_each<T: Sync>(items: &[T], f: impl Fn(&T) + Sync) {
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .clamp(1, 4)
        .min(items.len().max(1));
    if workers <= 1 {
        for item in items {
            f(item);
        }
        return;
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let next_ref = &next;
    let f_ref = &f;
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(move || loop {
                let i = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if i >= items.len() {
                    break;
                }
                f_ref(&items[i]);
            });
        }
    });
}

fn formatted_corpus() -> &'static [(PathBuf, String, String)] {
    static FORMATTED: OnceLock<Vec<(PathBuf, String, String)>> = OnceLock::new();
    FORMATTED.get_or_init(|| {
        let paths = corpus();
        let workers = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .clamp(1, 4)
            .min(paths.len().max(1));
        if workers <= 1 {
            return paths
                .into_iter()
                .map(|path| {
                    let src = std::fs::read_to_string(&path).unwrap();
                    let out = format_source(&src);
                    (path, src, out)
                })
                .collect();
        }
        let next = std::sync::atomic::AtomicUsize::new(0);
        let results: std::sync::Mutex<Vec<Option<(PathBuf, String, String)>>> =
            std::sync::Mutex::new((0..paths.len()).map(|_| None).collect());
        let paths_ref = &paths;
        let next_ref = &next;
        let results_ref = &results;
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let i = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if i >= paths_ref.len() {
                            break;
                        }
                        let path = paths_ref[i].clone();
                        let src = std::fs::read_to_string(&path).unwrap();
                        let out = format_source(&src);
                        local.push((i, (path, src, out)));
                    }
                    let mut guard = results_ref.lock().unwrap();
                    for (i, entry) in local {
                        guard[i] = Some(entry);
                    }
                });
            }
        });
        results.into_inner().unwrap().into_iter().map(Option::unwrap).collect()
    })
}

fn kinds(src: &str) -> Vec<TokKind> {
    lex(src).expect("lexes").into_iter().map(|t| t.kind).collect()
}

/// For each adjacent token pair, whether a line break separates them. This is
/// the precise content of "the formatter moves no line break": collapsing a run
/// of blank lines changes line *numbers*, but may never change which tokens
/// share a line.
fn line_splits(src: &str) -> Vec<bool> {
    let toks = lex(src).expect("lexes");
    toks.windows(2)
        .map(|w| src[w[0].span.end..w[1].span.start].contains('\n'))
        .collect()
}

#[test]
fn formatting_preserves_the_token_stream() {
    par_for_each(formatted_corpus(), |(path, src, out)| {
        assert_eq!(
            kinds(out),
            kinds(src),
            "{}: formatting changed the token stream",
            path.display()
        );
    });
}

#[test]
fn formatting_moves_no_line_break() {
    par_for_each(formatted_corpus(), |(path, src, out)| {
        assert_eq!(
            line_splits(out),
            line_splits(src),
            "{}: formatting moved a line break",
            path.display()
        );
    });
}

#[test]
fn formatting_is_idempotent() {
    par_for_each(formatted_corpus(), |(path, _, once)| {
        assert_eq!(format_source(once), *once, "{}: formatting is not stable", path.display());
    });
}

/// The reformat must be invisible to `git diff -w`, which is what makes a
/// 22k-line mechanical rewrite reviewable.
#[test]
fn formatting_changes_only_whitespace() {
    fn squeeze(s: &str) -> String {
        s.chars().filter(|c| !c.is_whitespace()).collect()
    }
    par_for_each(formatted_corpus(), |(path, src, out)| {
        assert_eq!(
            squeeze(out),
            squeeze(src),
            "{}: formatting changed more than whitespace",
            path.display()
        );
    });
}

fn check(input: &str, want: &str) {
    let got = format_source(input);
    assert_eq!(got.trim_end(), want, "input: {input:?}");
    assert_eq!(kinds(&got), kinds(input), "token stream changed: {input:?}");
}

#[test]
fn argument_lists_close_up_and_commas_open_up() {
    check(
        "fn map_at<T,A,B>(source: List<T>,begin: Cursor<T>) -> Reply<T,B> { f(a,b) }",
        "fn map_at<T, A, B>(source: List<T>, begin: Cursor<T>) -> Reply<T, B> { f(a, b) }",
    );
    check("fn f() -> Nat { g( x , y ) }", "fn f() -> Nat { g(x, y) }");
}

/// `<` is padded as a comparison and hugged as a delimiter, in one line.
#[test]
fn the_two_roles_of_angle_brackets() {
    check(
        "theorem t<A>(n: Nat, xs: List<A>): n<succ(n) { p }",
        "theorem t<A>(n: Nat, xs: List<A>): n < succ(n) { p }",
    );
}

/// `Pos<A>` is parser sugar whose AST keeps only the carrier, so its list is
/// found from the tokens around the carrier: a parameter run, a nested
/// carrier, and a function result, each beside a real comparison.
#[test]
fn pos_sugar_angle_brackets_are_delimiters() {
    check(
        "theorem t(a,b: Pos<Nat>,xs: Pos<List<Nat> >): 0<a { a_pos }",
        "theorem t(a, b: Pos<Nat>, xs: Pos<List<Nat>>): 0 < a { a_pos }",
    );
    check("fn ten(i: Nat) -> Pos<Nat> { 10 }", "fn ten(i: Nat) -> Pos<Nat> { 10 }");
}

#[test]
fn a_bind_arrow_is_spaced_and_hugs_its_paren() {
    check(
        "fn f(x: M) -> M { let a<-x; g(( <-x), a) }",
        "fn f(x: M) -> M { let a <- x; g((<- x), a) }",
    );
}

#[test]
fn projections_and_qualified_names_stay_tight() {
    check("fn f(p: Pair) -> Nat { p . fst }", "fn f(p: Pair) -> Nat { p.fst }");
    check("import nat::{le_refl, le_trans};", "import nat::{le_refl, le_trans};");
}

/// A braced pattern's `..` is padded like any brace content, while a
/// positional one hugs its parenthesis.
#[test]
fn a_rest_in_braces_keeps_the_padding() {
    check(
        "fn f(v: P) -> Nat { match v { P { x, ..} => x, P {..} => 0 } }",
        "fn f(v: P) -> Nat { match v { P { x, .. } => x, P { .. } => 0 } }",
    );
    check("fn f(s: S) -> Nat { match s { R(w, ..) => w } }", "fn f(s: S) -> Nat { match s { R(w, ..) => w } }");
}

/// An update's rest closer spaces its `:=` as every `:=` is.
#[test]
fn an_update_rest_closer_is_spaced() {
    check("fn f(s: S) -> S { s with { x = 1, ..:=omega } }", "fn f(s: S) -> S { s with { x = 1, .. := omega } }");
    // `{` before `..` is padded; the gap before `}` is the source's, as after
    // any other word (`Gap::Keep`).
    check("fn f(s: S) -> S { s with {.. := omega } }", "fn f(s: S) -> S { s with { .. := omega } }");
}

/// Inherited from the `tight-negation-spacing` lint, which this replaces.
#[test]
fn prefix_negation_is_written_tight() {
    check("theorem t(P: Type): ¬ P { p }", "theorem t(P: Type): ¬P { p }");
    check("fn f(b: Bool) -> Bool { ! b }", "fn f(b: Bool) -> Bool { !b }");
    check("fn f(n: Nat) -> Rat { ↑ n - 1 }", "fn f(n: Nat) -> Rat { ↑n - 1 }");
    check("fn f(x: u8) -> u8 { ~ x }", "fn f(x: u8) -> u8 { ~x }");
}

/// `⊕` is spaced as every infix operator is, and a width suffix stays glued
/// to its numeral: it is one token (issues/integer-literal-width-suffix.md).
#[test]
fn exclusive_or_is_spaced_and_a_suffix_stays() {
    check("fn f(x: u8) -> u8 { x⊕~x ⊕0x80u8 }", "fn f(x: u8) -> u8 { x ⊕ ~x ⊕ 0x80u8 }");
    check("fn f() -> u64 { 42u64+7u64 }", "fn f() -> u64 { 42u64 + 7u64 }");
}

/// `-` is both: subtraction where the parse puts it between two operands,
/// negation where it opens one. The two lex identically, so only the role
/// table can tell `d - 8` from `-8` (issues/fmt-infix-minus-tight.md).
#[test]
fn infix_minus_is_spaced_and_prefix_minus_tight() {
    check("fn f(d: Int) -> Int { d -8 }", "fn f(d: Int) -> Int { d - 8 }");
    check("fn f(d: Int) -> Int { d-8 }", "fn f(d: Int) -> Int { d - 8 }");
    check("fn f(d: Int) -> Int { - d }", "fn f(d: Int) -> Int { -d }");
    check("fn f(a, b: Int) -> Int { - a -  - b }", "fn f(a, b: Int) -> Int { -a -  -b }");
    check("fn f(a, b: Int) -> Int { (a) -(- b) }", "fn f(a, b: Int) -> Int { (a) - (-b) }");
    check("fn f(a, b, c: Int) -> Int { a+b -c }", "fn f(a, b, c: Int) -> Int { a + b - c }");
    check("fn f(x: Rat) -> Rat { (x -y).abs() }", "fn f(x: Rat) -> Rat { (x - y).abs() }");
    check("fn f(a: Int) -> Int { g(a) -h(-a, 1) }", "fn f(a: Int) -> Int { g(a) - h(-a, 1) }");
    check("theorem t(n: Nat): n -0 = n { p }", "theorem t(n: Nat): n - 0 = n { p }");
    check("fn f(i: Nat) -> Vec<Nat, i -1> { v }", "fn f(i: Nat) -> Vec<Nat, i - 1> { v }");
}

/// Without a parse a `-` has no role, and neither reading is guessed at.
#[test]
fn minus_is_left_alone_without_a_parse() {
    for src in ["fn f(a,b) -> { a -b ???\n", "fn f(a,b) -> { a - b ???\n", "fn f(a,b) -> { - b ???\n"] {
        let out = format_source(src);
        assert_eq!(out.trim_end(), src.trim_end().replacen("a,b", "a, b", 1), "guessed at `-`: {out:?}");
    }
}

#[test]
fn boolean_reflection_delimiters_are_written_tight() {
    check("theorem t(b: Bool): ⟦ b ⟧ { p }", "theorem t(b: Bool): ⟦b⟧ { p }");
    check(
        "theorem t(a, b: Bool): ⟦ ! a && b ⟧ { p }",
        "theorem t(a, b: Bool): ⟦!a && b⟧ { p }",
    );
}

/// The other half of that lint: a comment between operator and operand is not
/// whitespace, and closing the gap would swallow it.
#[test]
fn a_comment_after_a_prefix_operator_survives() {
    let src = "theorem t(P: Type): ¬ // why\n    P { p }\n";
    assert_eq!(format_source(src), src);
}

/// `?p` is the named hole and `? p` is an anonymous hole applied to `p`. The
/// lexer decides this by adjacency, so closing or opening that gap would change
/// the program — the one hazard the token-stream check exists to catch.
#[test]
fn hole_adjacency_is_never_edited() {
    for src in ["fn f() -> Nat { g(?p) }\n", "fn f() -> Nat { g(? p) }\n"] {
        assert_eq!(format_source(src), src, "edited a hole's adjacency");
    }
}

/// Anonymous-constructor injections lex the same spaced or tight, so the
/// formatter must not have an opinion it cannot justify.
#[test]
fn anonymous_constructor_injections_are_left_alone() {
    for src in ["fn f() -> T { ⟨a |⟩ }\n", "fn f() -> T { ⟨| b⟩ }\n", "fn f() -> T { ⟨a, b⟩ }\n"] {
        assert_eq!(format_source(src), src);
    }
}

/// Formatting is for source that does not compile, too.
#[test]
fn an_unparseable_file_is_still_formatted() {
    let out = format_source("fn f(a,b) -> { this is not heather");
    assert!(out.contains("f(a, b)"), "commas went unformatted: {out:?}");
}

/// With no parse there is no role for `<`, so it is left exactly as written
/// rather than guessed at in either direction.
#[test]
fn angle_brackets_are_left_alone_without_a_parse() {
    // The commas are still normalized; only the `<`/`>` spacing is deferred,
    // and it is deferred in *both* directions — neither closed up nor padded.
    for (src, want) in [
        ("fn f(x: Vec<T,A>) -> { ???\n", "fn f(x: Vec<T, A>) -> { ???"),
        ("fn f(x: Vec< T , A >) -> { ???\n", "fn f(x: Vec< T, A >) -> { ???"),
    ] {
        let out = format_source(src);
        assert_eq!(kinds(&out), kinds(src));
        assert_eq!(out.trim_end(), want, "guessed at `<`: {out:?}");
    }
}

#[test]
fn trailing_blanks_go_and_one_final_newline_stays() {
    assert_eq!(format_source("fn f() -> Nat { 0 }   \n\n\n\n"), "fn f() -> Nat { 0 }\n");
    assert_eq!(format_source("fn f() -> Nat { 0 }"), "fn f() -> Nat { 0 }\n");
}

#[test]
fn at_most_one_blank_line_between_items() {
    let src = "fn a() -> Nat { 0 }\n\n\n\n\nfn b() -> Nat { 1 }\n";
    assert_eq!(format_source(src), "fn a() -> Nat { 0 }\n\nfn b() -> Nat { 1 }\n");
}

/// A declared operator symbol has no operand to hug: `designation prefix - at
/// Int := neg` must not become `-at`. Both spellings lex identically, so no
/// invariant catches this — only the rule knowing what the `-` is doing.
#[test]
fn a_declared_operator_symbol_is_not_a_prefix_operator() {
    for src in [
        "designation prefix - at Int := neg\n",
        "designation prefix ! at Bool := not\n",
        "designation prefix ~ at BitVec(n) := BitVec::complement\n",
        "designation ⊕ at BitVec(n) := BitVec::bxor\n",
        "designation<A> ++ at List<A> := append\n",
        "designation < at Int := lt\n",
        "designation postfix ⁻¹ at Rat := inv\n",
        "designation ^ at Rat := pow\n",
    ] {
        assert_eq!(format_source(src), src, "restyled a declared symbol");
    }
}

/// The gate: the repository's own Heather source is already formatted.
///
/// A Rust test rather than a step in `scripts/test`, so the ordinary suite
/// enforces this without building the CLI in release. `scripts/fmt` is the
/// fixing half.
#[test]
fn repository_sources_are_formatted() {
    let root = repo_root();
    let unformatted: Vec<String> = corpus()
        .into_iter()
        .filter(|p| {
            let src = std::fs::read_to_string(p).unwrap();
            format_source(&src) != src
        })
        .map(|p| p.strip_prefix(&root).unwrap_or(&p).display().to_string())
        .collect();
    assert!(
        unformatted.is_empty(),
        "these files are not formatted; run `scripts/fmt`:\n  {}",
        unformatted.join("\n  ")
    );
}

/// `⁻¹` hugs its operand as a prefix operator does, and `^` is spaced as
/// every infix operator is.
#[test]
fn inverse_hugs_and_power_is_spaced() {
    assert_eq!(
        format_source("fn f(x: Rat) -> Rat { x ⁻¹ ^2 * x⁻¹ }\n"),
        "fn f(x: Rat) -> Rat { x⁻¹ ^ 2 * x⁻¹ }\n"
    );
}

#[test]
fn a_mode_hugs_what_it_marks() {
    // docs/language/sequencing-surface-design.md §24: `&` and `&mut` at the
    // head of an annotation or an argument; the infix `&` keeps its spaces.
    let src = "fn f(a: & A, b: & mut B) -> N { g(& mut b, x & y) }\n";
    assert_eq!(format_source(src), "fn f(a: &A, b: &mut B) -> N { g(&mut b, x & y) }\n");
    // A designation reference keeps its `&` alone.
    assert_eq!(format_source("fn f() -> R { g(&, x) }\n"), "fn f() -> R { g(&, x) }\n");
}

/// Return tuples (issues/named-dependent-return-tuples.md): a component list
/// spaces like an argument list, a returned view's `&` hugs what it marks,
/// a tuple's `<` is a delimiter, and the tuple expression and `let` pattern
/// are parentheses like any other.
#[test]
fn return_tuples_round_trip() {
    check(
        "fn f(line: List<u8>, k: u64) -> ( lo: u64,hi: u64 , f: & {line[lo..hi]} List<u8> ) { (k,k , line) }",
        "fn f(line: List<u8>, k: u64) -> (lo: u64, hi: u64, f: &{line[lo..hi]} List<u8>) { (k, k, line) }",
    );
    check("fn g(n: Nat) -> (Nat,Bool) { let (a,_) = h(n); (a , True) }", "fn g(n: Nat) -> (Nat, Bool) { let (a, _) = h(n); (a, True) }");
    check("fn s(a: &mut Nat, b: &mut Nat) -> Nat { a + b }", "fn s(a: &mut Nat, b: &mut Nat) -> Nat { a + b }");
    for src in [
        "fn f(line: List<u8>, k: u64) → (lo: u64, hi: u64, f: &{line[lo..hi]} List<u8>) { (k, k, line) }",
        "fn d<A>(n: Nat, xs: List<A>) → (v: List<A>, ok: v.len() = n, whole: &List<A>) { g(n, xs) }",
        "theorem t(x, y: Nat): swap(x, y) = (y, x, y + x) { refl }",
    ] {
        let src = format!("{src}\n");
        assert_eq!(format_source(&src), src, "a canonical return tuple moved");
    }
}

/// A compound assignment's operator stays against its `=`, which is what
/// makes the pair one (`Parser::at_compound_assign`), and is spaced as an
/// assignment around it; `==` is spaced as a relation.
#[test]
fn a_compound_assignment_keeps_its_operator_tight() {
    check(
        "fn f(n: u64) -> u64 { let mut x = n; x+=1; x -=2; x*= 3; x|=4; x&=5; x⊕=6; x }",
        "fn f(n: u64) -> u64 { let mut x = n; x += 1; x -= 2; x *= 3; x |= 4; x &= 5; x ⊕= 6; x }",
    );
    check("fn f(b: u8) -> Bool { b==1 || b==2 }", "fn f(b: u8) -> Bool { b == 1 || b == 2 }");
}
