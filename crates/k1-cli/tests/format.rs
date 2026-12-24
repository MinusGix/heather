//! `f"…{value}…"`, what a goal with one looks like, and what is said about a mistake in one.
//! `issues/format-strings.md` explains them.
mod programs;
use programs::{check, check_files, wrong_refusals};

#[test]
fn texts_with_values_in_them() {
    let (ok, text) = check("format", &[include_str!("format.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// A generated instance is there for whoever imports the type.
#[test]
fn another_file_uses_the_generated_text() {
    let (ok, text) = check_files("format-imported", &[
        "import std::world;\ninductive Color { Red, Green }\ngenerate show(Color);\n".to_owned(),
        "import self::a;\nimport std::text::show;\ntheorem red: f\"{Red}!\" = b\"Red!\" { Refl() }\n".to_owned(),
    ]);
    assert!(ok, "{text}");
}

const TYPES: &str = "import std::core; import std::world; import std::num;
inductive Color { Red, Green }
struct Point { x: ℕ, y: u8 }
generate show(Point);
struct F { f: ℕ → ℕ }
";

/// Each source, after the types above, and what its message has to say.
const REFUSED: &[(&str, &str)] = &[
    // Goals are written as programs are.
    (r#"theorem t(was, name: Text, n: ℕ, w: u8, p: Point): was ++ f"cat: {name}: {n} {w} {p} {n.hex(2)} {{}}\n" = b"" { ?goal }"#,
        "goal: was ++ f\"cat: {name}: {n} {w} {p} {Nat::hex(n, 2)} {{}}\\n\" == Nil\n"),
    (r#"theorem t(p: Point): f"{p}" = b"" { ?goal }"#, "goal: f\"{p}\" == Nil\n"),
    // At the brace.
    (r#"fn a(c: Color) → Text { f"it is {c}" }"#,
        ".hthr:6:34: error: this value can't be shown: there is no instance of `Show<Color>`. Write `generate show(Color);`, or an instance with the text that you want\n"),
    (r#"fn a(c: Option<ℕ>) → Text { f"{c}" }"#, "there is no instance of `Show<Option<Nat>>`. An instance says what its text is\n"),
    (r#"fn a<A>(x: A) → Text { f"{x}" }"#, "there is no instance of `Show<A>`. The type parameter can say that there is one: `<A: Show>`\n"),
    (r#"fn a → Text { f"{None}" }"#, "error: nothing says yet what type this value has, so it can't be shown. Write `(value: Type)`\n"),
    (r#"fn a(n: ℕ) → ℕ { f"{n}" }"#, "error: type mismatch\n"),
    // How it is written.
    (r#"fn a(n: ℕ) → Text { f"{n:08x}" }"#, "error: expected }. A width or a base is a call, as in `{n.hex(8)}`, found `:`\n"),
    (r#"fn a → Text { f"it is {}" }"#, "error: expected a value between the braces. Write `{{` and `}}` for the braces themselves, "),
    (r#"fn a → Text { f"it is }" }"#, "error: expected }}, which stands for one brace in f\"…\", found `}`\n"),
    (r#"fn a(n: ℕ) → Text { f"{n n}" }"#, "error: expected } after a value in f\"…\", found `n`\n"),
    (r#"fn a → Text { f"né" }"#, "error: a byte literal holds ASCII characters and `\\x` escapes\n"),
    // What can't be generated.
    ("generate show(F);", ".hthr:6:1: error: `show` can't be generated for this type: the field `f` of `F` is a function\n"),
    ("struct G { n: ℕ, c: Color } generate show(G);", ".hthr:6:29: error: the field `c` of `G` can't be shown: there is no instance of `Show<Color>`\n"),
    ("inductive V(n: ℕ) { V1 } generate show(V);", "error: `show` can't be generated for this type: `V` has a parameter that isn't a type, or more than 8\n"),
];

#[test]
fn goals_and_mistakes() { wrong_refusals("format-refused", TYPES, REFUSED) }

#[test]
fn the_class_has_to_be_imported() {
    let (ok, text) = check("format-alone", &["import std::core;\nfn a(n: Nat) → List<Nat> { f\"{n}\" }\n".to_owned()]).remove(0);
    assert!(!ok && text.contains("import std::text::show;"), "{text}");
}
