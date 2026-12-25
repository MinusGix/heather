//! What a user of `by read` sees for a function that has no code. The functions
//! that do have code are in `lib/native/examples`.
use std::{fs, path::{Path, PathBuf}, process::Command, thread};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
const IMPORTS: &str = "import std::word;\nimport native::native;\nimport native::forms;\n";

fn binary() -> PathBuf { env!("CARGO_BIN_EXE_heather").into() }

fn check_file(dir: &Path, name: &str, source: &str) -> (bool, String) {
    let file = dir.join(format!("{name}.hthr"));
    fs::write(&file, format!("{IMPORTS}{source}\n")).unwrap();
    let out = Command::new(binary()).args(["check", "--deny-axioms", "--root"]).arg(format!("{ROOT}/lib"))
        .arg("--cache").arg(format!("{ROOT}/target/k1-cache")).arg(&file).output().unwrap();
    (out.status.success(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
}

/// Check these sources, and give the output for each. The library is checked
/// first, so that they find it in the cache.
fn check(test: &str, sources: &[String]) -> Vec<(bool, String)> {
    let dir = std::env::temp_dir().join(format!("heather-native-read-{}-{test}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let library = check_file(&dir, "library", "");
    let mut out = vec![];
    for (k, some) in sources.chunks(4).enumerate() {
        thread::scope(|scope| {
            let dir = &dir;
            let runs: Vec<_> = some.iter().enumerate().map(|(i, s)| scope.spawn(move || check_file(dir, &format!("f{k}_{i}"), s))).collect();
            out.extend(runs.into_iter().map(|run| run.join().unwrap()));
        });
    }
    fs::remove_dir_all(&dir).unwrap();
    assert!(library.0, "{}", library.1);
    out
}

/// Each function `f`, with the expression that the message has to name, where in
/// the source that is, and why.
const REFUSED: &[(&str, &str, &str, &str)] = &[
    // Results that the code would leave out. Without a check these are accepted,
    // and the theorem says nothing.
    ("fn f(n: Nat) → Nat { n }", "Nat", "Nat {", "no register or buffer holds it"),
    ("fn f(x: BitVec(24)) → BitVec(24) { x }", "BitVec(24)", "BitVec(24) {", "no register or buffer holds it"),
    ("fn f(n: Nat, x: BitVec(n)) → BitVec(n) { x }", "BitVec(n)", "BitVec(n) {", "no register or buffer holds it"),
    ("fn f(x: BitVec(8), xs: List<List<BitVec(8)>>) → Pair<BitVec(8), List<List<BitVec(8)>>> { Pair::mk(x, xs) }", "List<List<BitVec(8)>>", "Pair<", "no register or buffer holds it"),
    ("fn f(x: BitVec(8), n: Nat) → Option<Pair<Nat, BitVec(8)>> { Some(Pair::mk(n, x)) }", "Nat", "Option<", "no register or buffer holds it"),
    ("fn f(x: BitVec(8), g: BitVec(8) → BitVec(8)) → Pair<BitVec(8), BitVec(8) → BitVec(8)> { Pair::mk(x, g) }", "BitVec(8) -> BitVec(8)", "Pair<", "no register or buffer holds it"),
    // Values that are not there at run time.
    ("fn f(n: Nat, x: BitVec(8)) → BitVec(8) {\n    match n {\n        Zero => x,\n        Succ(_) => BitVec::add(x, x)\n    }\n}", "n", "match n {", "this is a match on a number, which no word holds"),
    ("fn f(xs: List<BitVec(8)>, i: Nat, h: i < xs.len()) → BitVec(8) { at(xs, i, h) }", "i", "at(xs, i, h)", "no word holds this number"),
    ("fn f(xs: List<u8>, i: Nat, h: i < xs.len()) → u8 { xs[i] }", "i", "xs[i]", "no word holds this number"),
    ("fn f(xs: List<u8>, i: u64) → Bool { i.toNat() * xs.len() + 1 < 9 }", "i.toNat() * xs.len()", "i.toNat() * xs.len()", "a product of two numbers"),
    ("fn f(xs: List<u8>, i: u64) → Bool { 5000000000 * i.toNat() + 1 < 2 * xs.len() }", "5000000000 * i.toNat()", "5000000000 * i.toNat()", "less than 2 ^ 32 together"),
    ("fn f(xs: List<u8>, i: u64) → Bool { 5000000000 * (5000000000 * i.toNat()) < xs.len() }", "5000000000 * i.toNat()", "(5000000000 * i.toNat())", "this factor doesn't fit in 64 bits"),
    ("fn f(xs: List<u8>, i: u64, n: Nat) → Bool { i.toNat() + n < xs.len() }", "n", "i.toNat() + n < xs.len()", "no word holds this number"),
    ("fn f(n: Nat, x: u8) → u8 {\n    let mut t = 0;\n    for i in n { t := t + x; }\n    t\n}", "n", "for i in n", "no word holds this number"),
    ("fn f(n: u64, x: u8) → u8 {\n    let mut t = 0;\n    for i in n.toNat() + 1 { t := t + x; }\n    t\n}", "n.toNat() + 1", "n.toNat() + 1", "a sum of numbers that are only known when the program runs can be larger than every word"),
    // A match on a list reads places. A call for the rest of it would be one call for each item.
    ("fn f(xs: List<u8>) → u8 {\n    match xs {\n        [] => 0,\n        [x, ..rest] => x ⊕ f(rest)\n    }\n}", "xs", "xs {", "this goes through a list, one item after the other"),
    // The place is fine as it is, and a part of it isn't.
    ("fn f(xs: List<u8>, n: Nat, h: n + 1 < xs.len()) → u8 { xs[n + 1] }", "n", "xs[n + 1]", "no word holds this number"),
    ("inductive Tree {\n    leaf,\n    node(left: Tree, item: u8, right: Tree)\n}\n\nfn f(x: Tree) → u8 {\n    match x {\n        leaf => 0,\n        node(_, item, _) => item\n    }\n}", "x", "x {", "values of its type have others of the same type in them"),
    ("fn f(x: u8, h: x == 0 ∨ x == 1) → u8 {\n    match h {\n        Inl(_) => 5,\n        Inr(_) => 6\n    }\n}", "h", "h {", "a disjunction is a proof"),
    ("fn f(x: Option<Nat>, y: u8) → u8 {\n    match x {\n        None => y,\n        Some(n) => if n == 0 { 0 } else { y }\n    }\n}", "v4", "if n == 0", "no word holds this number"),
    // A form that needs an instance, and none is there.
    ("import native::totals;\n\nfn mixed(x, h: u64) → u64 { (h ⊕ x) * 1099511628211 }\n\nfn f(xs: List<u64>) → u64 { xs.foldr(mixed, 7) }", "xs", "xs.foldr", "`Native::foldr_loops` could read `xs.foldr(mixed, 7)`, but there is no instance of `CommMonoid<u64>(mixed)`"),
    ("fn f(g: BitVec(8) → BitVec(8), x: BitVec(8)) → BitVec(8) { g(x) }", "g(x)", "g(x)", "the function that is called here isn't known"),
    // Buffers and words are read whole.
    ("fn f(xs: List<BitVec(8)>) → BitVec(8) {\n    match xs {\n        Nil => BitVec::zero,\n        Cons(x, _) with (rest) => BitVec::add(x, rest)\n    }\n}", "xs", "xs {", "Use a loop over its places"),
    ("fn f(x: BitVec(8), xs: List<BitVec(8)>) → List<BitVec(8)> { Cons(x, xs) }", "[x, ..xs]", "Cons(x, xs)", "one piece at a time"),
    ("fn f(x: BitVec(24)) → Bool { BitVec::eq_bit(x, x) }", "24", "BitVec::eq_bit(x, x)", "a word of this width has no register"),
    // Lanes are in vector registers, all together.
    ("import std::data::lanes;\nfn f(x: Lanes<u32, 4>) → u32 { Lanes::together(λ x y => x + y, 0, x) }", "Lanes<u32>(4)", "u32 {", "a function that is called can't take or give lanes yet"),
    ("import std::data::lanes;\nfn f(x: u32) → Option<Lanes<u32, 4>> { Some(Lanes::all(4, x)) }", "Option<Lanes<u32>(4)>", "Option<", "a function that is called can't take or give lanes yet"),
    ("import std::data::lanes;\nfn f(x: u32) → u32 { Lanes::together(λ x y => x + y, 0, Lanes::all(3, x)) }", "Lanes::all(3, x)", "Lanes::all(3, x)", "a vector register holds 16 bytes"),
    ("import std::data::lanes;\nfn f(x: u32, n: Nat) → u32 { Lanes::together(λ x y => x + y, 0, Lanes::all(n, x)) }", "Lanes::all(n, x)", "Lanes::all(n, x)", "their number has to be known when the code is made"),
    ("import std::data::lanes;\nfn f(x: u32, i: u64, h: i.toNat() < 4) → u32 { (Lanes::all(4, x)).lane(i.toNat(), h) }", "Lanes::all(4, x)", "(Lanes::all(4, x)).lane", "which one it is has to be known when the code is made"),
    ("import std::data::lanes;\nfn f(b: Bool) → Bool { Lanes::any(Lanes::all::<Bool>(3, b)) }", "Lanes::mk(List::replicate(3, b), len_replicate(3, b))", "Lanes::all::<Bool>(3, b)", "this many answers don't fill one or more of them"),
];

/// The same where the function has others in it, or loops.
const REFUSED_WITHIN: &[(&str, &str, &str, &str)] = &[
    ("fn pick(xs: List<u8>, i: Nat, h: i < xs.len()) → u8 {\n    let y: u8 = 5;\n    y + xs[i]\n}\n\nfn f(xs: List<u8>, h: 7 < xs.len(), i: u8) → u8 {\n    let mut t = i;\n    for j in i { t := t + pick(xs, xs.len() / 2, by omega); }\n    t\n}", "match xs { [] => 0, [_, .._] with (ih) => Succ(ih) }", "y + xs[i]", "used by `pick`"),
    ("struct Range {\n    from: u64,\n    to: u64\n}\n\nfn width(r: Range, n: Nat) → u64 {\n    if r.from < r.to { r.to - r.from } else {\n        let y: u64 = if n == 2 { 1 } else { 2 };\n        r.from * y\n    }\n}\n\nfn f(r: Range, n: Nat, x: u64) → u64 {\n    let once = width(r, n) + x;\n    once * once\n}", "n", "n == 2", "(in `width`, used by `f`)"),
    ("fn f(xs: List<u8>, n: u64, h: n.toNat() <= xs.len(), g: u8 → u8) → u8 {\n    let mut t: u8 = 0;\n    for i in n {\n        let x = xs[i];\n        t := t + x;\n        if x < 10 {\n            t := t + g(x);\n        }\n    }\n    t\n}", "g(xs[v6.fst])", "g(x)", "the function that is called here isn't known"),
];

/// Goals that aren't a function to read, and what the message says.
const GOALS: &[(&str, &str)] = &[
    ("fn all(n: Nat) → u8 → u8 {\n    match n {\n        Zero => |x| x,\n        Succ(_) with (rest) => |x| rest(x * x + 1)\n    }\n}\n\nfn f(x: u8) → u8 { all(1000000)(x) }\n\nfn f::native → Native(f) { by read }", "more than 4,000 steps in a row"),
    ("theorem t: 0 == 0 { by read }", "`read` proves `Native(f)` or `Native::Asking(f)` for a function `f`"),
    ("fn t → Native(|x: BitVec(8)| x) { by read }", "it has no name. Define the function first"),
    ("fn f(x: BitVec(8)) → BitVec(8) { x }\nfn t → Native(f) { by read(f) }", "`read` takes no arguments"),
    ("fn again<A>(x: A, n: Nat, f: A → A) → A decreases n { match n { Zero => x, Succ(m) => again(f(x), m, f) } }\nfn f(x: u64, n: u64) → u64 { again(x, n.toNat(), λ x => x + 1) }\nfn t → Native(f) { by read }", "this function calls itself. Read it on its own, and `register native` the result"),
    ("fn IsZero(x: u8) → Sort { x = 0 }\nfn t → Native(IsZero) { by read }", "can't make code for `IsZero`: it takes or gives types, and there are none at run time"),
    ("fn first(A: Type, x: A, y: u8) → u8 { y }\nfn t → Native(first) { by read }", "If it works for any type, say which one you want, as in `Native(twice<Output>)`"),
    // Nobody could find `h` by looking at a term. Written as `h: ∥0 < len(xs)∥` it is fine.
    ("theorem first(xs: List<u8>, h: 0 < xs.len()): std::data::list::words::at(xs, 0, h) = std::data::list::words::at(xs, 0, h) { Refl() }\nregister native first;", "nothing says what its parameter 2 is"),
];

/// A `rule theorem` that can't be a rule for the optimizer, and what the message says.
const RULES: &[(&str, &str)] = &[
    // It isn't true.
    ("rule theorem t(x, y: BitVec(64)): x - y == y - x { by bv_decide }", "bv_decide: the goal can be false"),
    // It is true, and the compiler can't use it.
    ("rule theorem t(x: BitVec(64)): x & 255 < 256 { by bv_decide }", "a rule is a theorem that ends in `l == r`"),
    ("rule theorem t(x, y: BitVec(64)): x - x == y - y { by bv_decide }", "the left side of this rule doesn't mention `y`"),
    ("rule theorem t(x: BitVec(64)): x == x + 0 { by bv_decide }", "the left side of a rule is an operation on something"),
    ("rule theorem t(x: BitVec(64)): x + 0 == (if x < 5 { x } else { x }) { by bv_decide }", "a side of this rule has an `if`, a `match` or a loop"),
    ("rule theorem t(xs: List<u8>): xs.len() == xs.len() { Refl() }", "a variable of a rule is a word or a bit"),
    ("rule theorem t(x: BitVec(64), k: Nat): x << k == x << k { Refl() }", "A width comes before all of those"),
    ("rule theorem t(x, y: BitVec(64), h: Native::Constant(x + y)): x + y == y + x { by bv_decide }", "`Constant` takes a variable of the rule"),
    ("rule theorem t({ n: Nat }, x: BitVec(n), h: n < 8): x + x == x + x { Refl() }", "no widths fulfill the conditions of this rule"),
];

/// Names that the compiler's own library has too.
const OWN_NAMES: &str = "struct Left { push: u8 }
fn left(x: u8) → u8 { x + 1 }
fn before(x: Left, Tree: u8) → u8 { left(x.push) + Tree }
fn before::native → Native(before) { by read }";

#[test]
fn the_names_of_the_compiler_are_free() {
    let (ok, text) = check("names", &[OWN_NAMES.to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Some hundred operations in a row can be read. Beyond what a proof may nest,
/// the message names the function that is at fault and says what the limit is.
#[test]
fn long_functions_are_read() {
    let mix = |n: usize| format!("fn f(x, y: u64) → u64 {{ {} }}", (0..n).map(|k| format!("(x * {k} + y)")).collect::<Vec<_>>().join(" ⊕ "));
    let lets = |n: usize| format!("fn f(x: u64) → u64 {{\n    let a0 = x;\n{}    a{n}\n}}", (0..n).map(|k| format!("    let a{} = a{k} * {} + x;\n", k + 1, k + 3)).collect::<String>());
    let read = |f: String| format!("{f}\n\nfn f::native → Native(f) {{ by read }}");
    let [mixed, bound, deep] = &check("long", &[read(mix(500)), read(lets(500)), read(mix(600))])[..] else { unreachable!() };
    assert!(mixed.0, "{}", mixed.1);
    assert!(bound.0, "{}", bound.1);
    assert!(!deep.0 && deep.1.contains(":6:1: error: the term that `f::native` was elaborated to nests more than 4000 levels deep"), "{}", deep.1);
}

/// What a call asks for is about values, and a value is a whole computation. Each step is in the
/// next one twice, so written out it would have a million million parts. The second function has
/// a number that no register holds, so one of its hypotheses isn't said.
#[test]
fn a_hypothesis_about_a_long_computation_is_read() {
    let steps: String = (0..40).map(|k| format!("    let a{} = a{k} * a{k} + x;\n", k + 1)).collect();
    let source = format!("fn next(y: u64, m: Nat, small: y < 100, fits: y.toNat() < m) → u64 {{ y + 1 }}\n\n\
        fn f(x, n: u64, m: Nat, all: ∀ y: u64, y.toNat() < m) → u64 {{\n    let a0 = x;\n{steps}    \
        if small: a40 < 100 {{ next(a40, m, small, all(a40)) }} else {{ 0 }}\n}}\n\nfn f::native → Native(f) {{ by read }}");
    let (ok, text) = check("claims", &[source]).remove(0);
    assert!(ok, "{text}");
}

/// Blocks of memory, as `lib/native/examples/own_blocks.hthr` has them: a function `f`, with where the
/// message points and why.
const BLOCKS: &[(&str, &str, &str)] = &[
    // The caller's block. Two changed ones need two blocks, and nothing says how to make its other one.
    ("fn f(s: Slots<u64, 4>, x: u64) → Slots<u64, 4> × Slots<u64, 4> {\n    let mut a := s;\n    a[1] := x;\n    let mut b := s;\n    b[2] := x;\n    (a, b)\n}", "b)", "this block was changed or handed on before, and here the one from before is used"),
    // A call that changes the block has it for good. Reading the old one would be fine, and changing it isn't.
    ("fn put(s: Slots<u64, 4>, x: u64) → Slots<u64, 4> { let mut s := s; s[0] := x; s }\n\nfn put::native → Native(put) { by read }\n\nregister native put::native;\n\n\
        fn f(s: Slots<u64, 4>, x: u64) → Slots<u64, 4> × Slots<u64, 4> {\n    let t := put(s, x);\n    let mut b := s;\n    b[1] := x;\n    (t, b)\n}", "b)", "this block was changed or handed on before, and here the one from before is used"),
    // Each round would change it.
    ("fn f(n: u64, s: Slots<u64, 4>) → u64 {\n    let mut sum := 0;\n    for i in n {\n        let mut t := s;\n        t[0] := i;\n        sum := sum + t.get(0, Slots::written_set(s, 0, i, by omega));\n    }\n    sum\n}", "t.get(0", "this block comes from outside of the loop, and each round would change it"),
    ("fn f(n: Nat) → Slots<u64, n> { Slots::new<u64, n>() }", "n>()", "no word holds this number"),
    ("fn f(n: u64) → Slots<Bool, n.toNat()> { Slots::new<Bool, n.toNat()>() }", "Slots<Bool", "so far each place of a block holds a word"),
];

#[test]
fn a_block_is_used_up_by_a_change() {
    let imports = |own: &str| format!("import std::memory::slots;\n{own}\n");
    let read = |f: &str| format!("{f}\n\nfn f::native → Native(f) {{ by read }}");
    let mut sources: Vec<_> = BLOCKS.iter().map(|(f, ..)| imports("import native::slots;\n") + &read(f)).collect();
    // The operations are registered, and here they aren't imported.
    sources.push(imports("") + &read("fn f(x: u64) → u64 {\n    let mut s := Slots::new<u64, 3>();\n    s[0] := x;\n    s.get(0, by ground())\n}").replace("by ground()", "Slots::written_set(_, 0, x, by omega)"));
    let cases = BLOCKS.iter().copied().chain([("without the import", "Slots::new<u64, 3>()", "come with `import native::slots;`")]);
    for (((f, place, why), source), (ok, text)) in cases.zip(&sources).zip(check("blocks", &sources)) {
        assert!(!ok && text.contains(why) && points_at(source, &text, place), "{f}\n{text}");
    }
}

/// Numbers in ℕ in a struct, and blocks of a size in ℕ, as `lib/native/examples/raw_vec.hthr` has them: a function `f`, its goal,
/// where the message points and why.
const NUMBERS: &[(&str, &str, &str, &str)] = &[
    // Nothing says how large it is, and a proof that says nothing of that doesn't help.
    ("struct Reading { text: List<u8>, at_: Nat }\n\nfn f(r: Reading) → u64 { BitVec::ofNat(r.at_) }", "Native(f)", "r.at_)", "nothing in `Reading` says how large this number is"),
    ("struct Reading { text: List<u8>, at_: Nat, some: 0 < at_ }\n\nfn f(r: Reading) → u64 { BitVec::ofNat(r.at_) }", "Native(f)", "r.at_)", "nothing in `Reading` says how large this number is"),
    ("fn f(v: &mut RawVec<u64>, x: u64) { v.push(x); }", "Native(f)", "v.push(x)", "a word may not be able to count so many places, and then the code can't go on. `Native::Asking(f)` in the place of `Native(f)`"),
    ("fn f(v: RawVec<u64>, n: u64) → RawVec<u64> { RawVec::with_room(v.room * n.toNat()) }", "Native::Asking(f)", "v.room * n", "a product of two numbers that are only known when the program runs"),
    // What it had printed when it stops has to be a beginning of what it prints. A loop shows that, and so does what follows a push.
    ("fn f(n: u64, v: &mut RawVec<u64>, out: &mut Output) → Unit { if some: 0 < n { v.push(n); let _ := out.send(b\".\"); f(n - 1, &mut v, &mut out); } }", "Native::Asking(f)", "Unit", "it calls itself, it is lent something from outside, such as an output, and it may ask for more memory than there can be"),
    ("fn f(v: &mut RawVec<u64>, a: Output, b: &mut Output) → Output { v.push(1); let x := b; b := a; x }", "Native::Asking(f)", "f(v", "what was printed until then has to be a beginning of what the function prints. So the rest may only add to `b.thing`"),
];

#[test]
fn a_struct_has_to_say_how_large_its_numbers_are() {
    let sources: Vec<_> = NUMBERS.iter().map(|(f, goal, ..)| format!("import std::memory::vec::raw;\nimport std::world::output;\nimport native::asking;\nimport native::lent;\nimport native::sending;\nimport native::slots;\n\n{f}\n\nfn f::native → {goal} {{ by read }}")).collect();
    for ((&(f, _, place, why), source), (ok, text)) in NUMBERS.iter().zip(&sources).zip(check("numbers", &sources)) {
        assert!(!ok && text.contains(why) && points_at(source, &text, place), "{f}\n{text}");
    }
}

/// Whether the first message is about the part of the source that starts so.
fn points_at(source: &str, text: &str, place: &str) -> bool {
    let mut at = text.split(':').skip(1).map_while(|n| n.parse::<usize>().ok());
    let (Some(line), Some(column)) = (at.next(), at.next()) else { return false };
    let line = source.lines().nth(line - 1 - IMPORTS.lines().count()).unwrap_or_default();
    line.chars().skip(column - 1).collect::<String>().starts_with(place)
}

#[test]
fn what_has_no_code_is_refused_with_the_expression_at_fault() {
    // Each problem, with the start of its message and the reason in it.
    let mut cases: Vec<_> = REFUSED.iter().chain(REFUSED_WITHIN).map(|(f, at, place, why)| {
        (format!("{f}\n\nfn f::native → Native(f) {{ by read }}"), format!("`read` can't make code for `{at}`: "), *place, *why)
    }).collect();
    cases.extend(GOALS.iter().map(|(goal, why)| (goal.to_string(), String::new(), "", *why)));
    let sources: Vec<_> = cases.iter().map(|c| c.0.clone()).collect();
    let wrong: Vec<_> = cases.iter().zip(check("refused", &sources))
        .filter(|((source, start, place, why), (ok, text))| *ok || !text.contains(start) || !text.contains(why) || !points_at(source, text, place))
        .map(|((source, start, place, why), (_, text))| format!("{source}\nexpected `{start}` … `{why}` at `{place}` in\n{text}")).collect();
    assert!(wrong.is_empty(), "{} of {}:\n\n{}", wrong.len(), cases.len(), wrong.join("\n\n"));
}

#[test]
fn what_can_not_be_a_rule_is_refused_where_it_is_stated() {
    let mut sources: Vec<_> = RULES.iter().map(|(rule, _)| format!("import std::tactic::bv_decide;\nimport native::optimize::rules;\n\n{rule}")).collect();
    sources.push("import std::tactic::bv_decide;\n\nrule theorem t(x: BitVec(64)): x + 0 == x { by bv_decide }".into());
    let whys = RULES.iter().map(|r| r.1).chain(["a `rule theorem` needs `import native::optimize::rules;`"]);
    let wrong: Vec<_> = sources.iter().zip(whys).zip(check("rules", &sources)).filter(|((_, why), (ok, text))| *ok || !text.contains(why))
        .map(|((source, why), (_, text))| format!("{source}\nexpected `{why}` in\n{text}")).collect();
    assert!(wrong.is_empty(), "{} of {}:\n\n{}", wrong.len(), sources.len(), wrong.join("\n\n"));
}
