//! Declarations that call themselves, and what is said where nothing shows that this ends.
mod programs;
use programs::{check, check_files, wrong_refusals};

#[test]
fn a_function_calls_itself_wherever_that_ends() {
    let (ok, text) = check("recursion", &[include_str!("recursion.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Ackermann's function, and others that need an order of the library.
#[test]
fn something_else_than_a_number_gets_smaller() {
    let (ok, text) = check("descent", &[include_str!("descent.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// A shared guard suffices for all sixty-four calls. In the second
/// function only the last guard rules out zero.
#[test]
fn a_decrease_can_use_an_early_or_a_late_guard() {
    use std::fmt::Write;
    let mut source = String::from("import std::word;\nfn down(k: ℕ) → ℕ decreases k { if k == 0 { 0\n");
    for i in 1..64 {
        writeln!(source, "}} else if k == {i} {{ {i} + down(k - 1)").unwrap();
    }
    source.push_str("} else { 1 + down(k - 1) } }
        theorem start: down(0) = 0 { rw(down_eq(0)); Refl() }
        fn later(k: ℕ) → ℕ decreases k {
            if k == 8 { 1 } else if k == 9 { 2 } else if k == 0 { 3 } else { later(k - 1) }
        }
        theorem later_zero: later(0) = 3 { rw(later_eq(0)); Refl() }");
    let (ok, text) = check("decrease-guards", &[source]).remove(0);
    assert!(ok, "{text}");
}

/// A test in the next argument uses the proof bound by the outer
/// condition. In both of its arms the argument must still get smaller.
#[test]
fn a_decrease_can_split_on_a_test_with_a_proof_argument() {
    let source = "import std::word;
        fn walk_down(n: ℕ, read: (i: ℕ) → i < 100 → ℕ) → ℕ decreases n {
            if n == 0 {
                0
            } else {
                1 + walk_down(if low: n < 100 {
                    if read(n, low) = 0 { n - 1 } else { n - 2 }
                } else { 0 }, read)
            }
        }";
    let mut cases = check("decrease-under-test", &[
        source.to_owned(), source.replace("n - 1", "n"), source.replace("n - 2", "n"),
    ]).into_iter();
    let (ok, text) = cases.next().unwrap();
    assert!(ok, "{text}");
    for (ok, text) in cases {
        assert!(!ok && text.contains("decreases proof failed for `walk_down`"), "{text}");
    }
}

const LIBRARY: &str = "import std::core; import std::num; import std::data;\n";
const NOT_SHOWN: &str = "is the function that is being declared here, and nothing shows that the recursion ends.";

/// Each source, and what its message has to say.
#[test]
fn recursion_that_may_not_end_is_refused() {
    wrong_refusals("recursion-refused", LIBRARY, &[
        ("fn f(n: ℕ) → ℕ { if n = 7 { 0 } else { f(n - 1) } }",
            &format!(":2:40: error: `f` {NOT_SHOWN} `n` doesn't get smaller at each call (omega: counterexample to n - 1 < n [n = 0]). \
                If another number does, write it after the type, as in `decreases n`\n")),
        ("fn f(n, m: ℕ) → ℕ { if n < m { f(n + 1, m + 1) } else { 0 } }",
            &format!("`f` {NOT_SHOWN} None of these gets smaller at each call: `n`, `m`, ")),
        ("fn f(xs: List<ℕ>) → ℕ { Succ(match xs { Nil => 0, Cons(x, r) => f(Cons(0, r)) }) }",
            &format!("`f` {NOT_SHOWN} `xs.len()` doesn't get smaller at each call")),
        // Without a call there is nothing to look for.
        ("fn f(n: ℕ) → ℕ { let g := f; 3 }",
            &format!(":2:27: error: `f` {NOT_SHOWN} It does if each call is on a part of a parameter")),
        // The equation would have a name that is there already.
        ("theorem f_eq: 1 = 1 { Refl() } fn f(n: ℕ) → ℕ { if n = 0 { 0 } else { f(n / 2) } }",
            ":2:35: error: the recursion of `f` ends because a number gets smaller, and such a function comes with the equation `f_eq`. This module already declares that name\n"),
        // Neither the first guard nor the full context justifies this call.
        ("fn later(k: ℕ) → ℕ decreases k { if k == 8 { 1 } else if k == 9 { 2 } else if k == 0 { 3 } else { later(k) } }",
            "decreases proof failed for `later`: omega: counterexample to k < k"),
        // Same goal and depth as in the first arm, but the crucial guard changed.
        ("fn sibling(k: ℕ) → ℕ decreases k {
            if 0 < k { if k == 7 { 0 } else if k == 8 { 0 } else { sibling(k - 1) } }
            else { if k == 1 { 0 } else if k == 2 { 0 } else { sibling(k - 1) } }
        }", "decreases proof failed for `sibling`: omega: counterexample to k - 1 < k [k = 0]"),
        // One that is written down is the only one that is tried.
        ("fn f(n, m: ℕ) → ℕ decreases m { if 0 < n { f(n - 1, m) } else { 0 } }",
            "decreases proof failed for `f`: omega: counterexample to m < m [m = 0"),
        ("theorem t(n: ℕ): n = n decreases n { t(n) }",
            "decreases proof failed for `t`: omega: counterexample to n < n [n = 0]\n"),
        // The other values keep what is known about the ones that are matched.
        ("fn f(xs, ys: List<ℕ>) → ℕ decreases xs.len() { match (xs, ys) { (Cons(_, _), Cons(_, r)) => f(xs, ys), _ => 0 } }",
            "decreases proof failed for `f`: omega: counterexample to"),
        // Errors in the body are told once, though it is read once per constructor.
        ("fn f(n: ℕ) → ℕ { let z := 1; match n { 0 => 0, 0 => 1, k + 1 => f(k) } }",
            ":2:53: error: duplicate arm or unreachable pattern\n"),
        ("fn f(n: ℕ) → ℕ { let z := 1; match n { 0 => 0, k + 1 => f(k) + missing } }",
            ":2:64: error: unknown name `missing`\n"),
    ]);
}

#[test]
fn an_order_has_to_go_down() {
    wrong_refusals("descent-refused", LIBRARY, &[
        ("fn f(m, n: ℕ) → ℕ decreases (m, n) { if 0 < n { f(m + 1, n - 1) } else { 0 } }",
            "decreases proof failed for `f`: omega: counterexample to m + 1 < m [m = 0, n = 1]. The first part of a pair has to get smaller, \
                or stay the same while the second one gets smaller\n"),
        ("fn f(m, n: ℕ) → ℕ decreases (m, n) { if 0 < n { f(m, n) } else { 0 } }",
            "decreases proof failed for `f`: omega: counterexample to n < n [n = 1]\n"),
        ("fn f(b: Bool) → ℕ decreases b { if b { f(false) } else { 0 } }",
            "this can't be what gets smaller: nothing says which values of `Bool` are smaller. An instance of `Descent` from"),
        ("fn f(n: ℕ, b: Bool) → ℕ decreases (n, b) { if b { f(n, false) } else { 0 } }",
            "this can't be what gets smaller: nothing says which values of `Nat × Bool` are smaller."),
        ("fn f(n: ℕ) → ℕ decreases ℕ { if 0 < n { f(n - 1) } else { 0 } }",
            ":2:26: error: this can't be what gets smaller: `Nat` is a type, and a value has to get smaller. Write the one that does at each call, as in `decreases n`\n"),
        ("fn f(n, m: ℕ) → ℕ decreases (n, ℕ) { if 0 < n { f(n - 1, m) } else { 0 } }",
            ":2:33: error: this can't be what gets smaller: `Nat` is a type"),
        ("fn f(n: ℕ) → ℕ decreases missing { if 0 < n { f(n - 1) } else { 0 } }",
            "this can't be what gets smaller: unknown name `missing`\n"),
        ("import std::data::list::work;\nfn f(todo: List<ℕ>) → ℕ decreases Work::mk(todo) { match todo { Nil => 0, Cons(n, rest) => f(rest) } }",
            "a proof of `Work::mk(rest).less(Work::mk([n, ..rest]))` has to be in scope, as from `have`\n"),
        ("fn f(m, n: ℕ) → ℕ decreases (m, n) { if 0 < n { g(m, n - 1) } else { 0 } }\nfn g(m, n: ℕ) → ℕ decreases n { if 0 < n { f(m, n - 1) } else { 0 } }",
            "`f` and `g` call each other, so what gets smaller has to be of one type for all of them\n"),
        ("fn f(n, m: ℕ) → ℕ { if n < m { f(n + 1, m + 1) } else { 0 } }",
            "`n + m`, `(n, m)` and `(m, n)`. If another number does, write it after the type, as in `decreases n + m`\n"),
        ("fn Nat::ack(m, n: ℕ) → ℕ { match m { Zero => n + 1, Succ(k) => match n { Zero => k.ack(1), Succ(j) => k.ack(m.ack(j)) } } }",
            "A pair gets smaller at each call, compared from left to right. Write it after the type: `decreases (m, n)`\n"),
        // The recursion ends here, and something else is wrong.
        ("theorem t(n: ℕ): n = n { if n < 10 { Refl() } else { have before := t(n / 10); by omega(before) } }", "omega takes no arguments\n"),
    ]);
    // Without the library's order there is only `<`.
    wrong_refusals("descent-not-there", "", &[
        ("fn f(m, n: Nat) → Nat decreases (m, n) { f(m, n) }",
            "this can't be what gets smaller: a pair of numbers is compared from left to right with an order of the library. Add `import std::core;`\n"),
        ("inductive Two { A, B }\nfn f(x: Two) → Nat decreases x { f(x) }",
            "this can't be what gets smaller: its type is `Two`, and only numbers have an order here. The library has orders for other types. Add `import std::core;`\n"),
    ]);
}

/// A message leaves out the proof that comes with each call.
#[test]
fn a_call_is_shown_as_it_is_written() {
    wrong_refusals("recursion-shown", LIBRARY, &[
        ("fn half(n: ℕ) → ℕ { if h: 1 < n { have k: half(n - 2) ≤ 3 := by omega; 1 } else { 0 } }",
            "error: omega: counterexample to half(n - 2) <= 3 [half(n - 2) = 4, n = 2]\n"),
        ("fn half(n: ℕ) → ℕ { if h: 1 < n { have k: half(n - 2) ≤ 3 := ?goal; 1 } else { 0 } }",
            ":2:62: error: unsolved hole `?goal`\n"),
        ("fn half(n: ℕ) → ℕ { if h: 1 < n { have k: half(n - 2) ≤ 3 := ?goal; 1 } else { 0 } }",
            "\ngoal: half(n - 2) <= 3\n"),
        ("fn f(n: ℕ) → ℕ { let y := 3; match n { 0 => 0, k + 1 => ?goal } }",
            "error: unsolved hole `?goal`\n"),
    ]);
}

/// Another module sees the function and its equation, also when the first one
/// comes from the cache.
#[test]
fn a_measure_that_was_found_is_there_for_others() {
    let sources = [
        "import std::core; import std::num; fn thirds(n: ℕ) → ℕ { if 2 < n { thirds(n - 3) + 1 } else { 0 } }
            theorem small(n: ℕ): thirds(n) ≤ n { rw(thirds_eq(n)); if 2 < n { have h := small(n - 3); by omega } else { by omega } }".to_owned(),
        "import std::core; import std::num; import a; theorem ten: thirds(10) = 3 { Refl() }
            theorem step(n: ℕ, h: 2 < n): thirds(n) = thirds(n - 3) + 1 { rw(thirds_eq(n)); if 2 < n { Refl() } else { by omega } }
            theorem least(n: ℕ): thirds(n) ≤ n + 1 { have h := small(n); by omega }".to_owned(),
    ];
    for _ in 0..2 {
        let (ok, text) = check_files("recursion-others", &sources);
        assert!(ok, "{text}");
    }
}

#[test]
fn neighbours_call_each_other() {
    let (ok, text) = check("together", &[include_str!("together.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// They compute on `Succ(k)` as one function does, if each call is on a part.
#[test]
fn neighbours_compute_on_parts() {
    let (ok, text) = check("together-parts", &[include_str!("together_parts.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// What is made for a group isn't counted.
#[test]
fn a_group_counts_as_what_is_written() {
    let group = "fn f(n: ℕ) → ℕ { match n { Zero => 0, Succ(k) => g(k) } } fn g(n: ℕ) → ℕ { match n { Zero => 0, Succ(k) => f(k) } }";
    let counts: Vec<usize> = check("together-count", &[LIBRARY.to_owned(), format!("{LIBRARY}{group}")]).into_iter().map(|(ok, text)| {
        assert!(ok, "{text}");
        text.split_once("checked ").unwrap().1.split_once(' ').unwrap().0.parse().unwrap()
    }).collect();
    assert_eq!(counts[1], counts[0] + 2);
}

const ROSES: &str = "mutual { inductive Rose { Node(label: ℕ, kids: Roses) } inductive Roses { RNil, RCons(head: Rose, tail: Roses) } } ";

#[test]
fn wrong_groups_are_refused() {
    let roses = |text: &str| format!("{ROSES}{text}");
    let [dotted, missing_arm, foreign_arm] = [
        "fn Rose::total(r: Rose) → ℕ { match r { Node(l, k) => l + k.total() } } fn Roses::total(r: Roses) → ℕ { match r { RNil => 0, RCons(h, t) => h.total() } }",
        "fn empty(r: Roses) → Bool { match r { RNil => true } }",
        "fn empty(r: Roses) → Bool { match r { Node(a, b) => true, _ => false } }",
    ].map(roses);
    wrong_refusals("together-refused", LIBRARY, &[
        ("fn f(n: ℕ) → ℕ { g(n) } fn g(n: ℕ) → ℕ { f(n) }",
            ":2:4: error: nothing shows that the recursion of `f`, `g` ends, which are defined together. Write a number that gets smaller at each call \
                after the type of each, as in `decreases n`. With `n` for `f`, `n` for `g` it fails `f` and `g` call each other, and the number stays the same all the way round\n"),
        ("fn f(n: ℕ) → ℕ decreases n { g(n + 1) } fn g(n: ℕ) → ℕ decreases n { f(n) }",
            "decreases proof failed for `g`: omega: counterexample to n + 1 < n"),
        ("fn f(b: Bool) → ℕ { g(b) } fn g(b: Bool) → ℕ { f(b) }",
            "`f` calls itself through the functions next to it, and no parameter of it is a number or has a size that could get smaller."),
        ("fn f(n: ℕ) → ℕ { let h := g; 0 } fn g(n: ℕ) → ℕ { f(n) }",
            "error: recursive reference to `g` must be directly called\n"),
        ("fn f(n: ℕ) → ℕ { match n { Zero => 0, Succ(k) => g(k) } } fn g(n: ℕ) → Type { match n { Zero => ℕ, Succ(k) => { let x := f(k); ℕ } } }",
            "error: `f` and `g` call each other, and what they give back is in different universes. That isn't supported yet\n"),
        // The parameters are read twice, and told once.
        ("fn f(n: Nope) → ℕ { g(n) } fn g(n: ℕ) → ℕ { f(n) }", ":2:9: error: unknown name `Nope`\n"),
        ("fn f(n: ℕ) → ℕ { match n { Zero => 0, Succ(k) => g(k, true) } } fn g(n, m: ℕ) → ℕ { match n { Zero => 0, Succ(k) => f(k) } }",
            "error: type mismatch\n"),
        ("theorem f_eq: 1 = 1 { Refl() } fn f(n: ℕ) → ℕ { match n { Zero => 0, Succ(k) => g(k) } } fn g(n: ℕ) → ℕ { match n { Zero => 0, Succ(k) => f(k) } }",
            "`f_eq`"),
        // Only neighbours are defined together.
        ("fn f(n: ℕ) → ℕ { match n { Zero => 0, Succ(k) => g(k) } } theorem between: 1 = 1 { Refl() } fn g(n: ℕ) → ℕ { f(n) }",
            "error: unknown name `g`. It is declared further down, and only what is above can be used. Functions that call each other have to stand next to each other, and so do such theorems\n"),
        (&dotted, "error: unknown field or method `total` on `Roses`. It is declared further down. If `Roses::total` stands next to this one and they call each other, write this call as `Roses::total(…)`\n"),
        // A call is shown as it is written.
        ("fn f(n: ℕ) → ℕ { match n { Zero => 0, Succ(k) => { have h: g(k) ≤ 3 := ?goal; 1 } } } fn g(n: ℕ) → ℕ { match n { Zero => 0, Succ(k) => f(k) } }",
            "\ngoal: g(k) <= 3\n"),
        (&missing_arm, "error: missing arm"),
        (&foreign_arm, "error: `Node` isn't a constructor of `Roses`. It has `RNil`, `RCons`."),
    ]);
}

/// The same from another module, which finds the names, the equations and what
/// is private, also when the first one comes from the cache.
#[test]
fn others_use_functions_that_call_each_other() {
    let sources = [
        "import std::core; import std::num;
            fn even<A>(a: A, n: ℕ) → Bool { match n { Zero => true, Succ(k) => odd(a, k) } }
            priv fn odd<A>(a: A, n: ℕ) → Bool { match n { Zero => false, Succ(k) => even(a, k) } }
            fn Go::there(n, sum: ℕ) → ℕ { match n { Zero => sum, Succ(k) => Go::back(k, sum + 1) } }
            fn Go::back(n, sum: ℕ) → ℕ { match n { Zero => sum, Succ(k) => Go::there(k, sum + 1) } }".to_owned(),
        "import std::core; import std::num; import a; theorem six: even(true, 6) = true { Refl() }
            theorem step(n: ℕ): Go::there(Succ(n), 0) = Go::back(n, 1) { Go::there_eq(Succ(n), 0) }
            theorem seven: Go::there(5, 2) = 7 { by simp }".to_owned(),
    ];
    for _ in 0..2 {
        let (ok, text) = check_files("together-others", &sources);
        assert!(ok, "{text}");
    }
    let hidden = [sources[0].clone(), "import std::core; import std::num; import a; theorem five: odd(true, 5) = true { Refl() }".to_owned()];
    let (ok, text) = check_files("together-hidden", &hidden);
    assert!(!ok && text.contains("name `odd` is private or not exported"), "{text}");
}

#[test]
fn decreases_equation_with_proof_arguments() {
    let src = "\
        import std::memory::moving;\n\
        axiom slot_fits<K: Hash + Compare, V, homes: Nat, room: Nat, n: Nat>(\n\
            t: Table<K, V, homes, room>, slots: Marked<Pair<Pair<Nat, K>, V>, n>, i: Nat,\n\
            fits: t.count + List::used(List::drop(slots.list(), i)) <= room,\n\
        ): t.count + List::used([(Marked::take(slots, i)).fst]) <= room;\n\
        axiom rest_fits<K: Hash + Compare, V, homes: Nat, room: Nat, n: Nat>(\n\
            t: Table<K, V, homes, room>, slots: Marked<Pair<Pair<Nat, K>, V>, n>, i: Nat,\n\
            fits: t.count + List::used(List::drop(slots.list(), i)) <= room,\n\
        ): (t.with_slot((Marked::take(slots, i)).fst, slot_fits(t, slots, i, fits))).count + List::used(List::drop((Marked::take(slots, i)).snd.list(), i + 1)) <= room;\n\
        fn pour<K: Hash + Compare, V, homes: Nat, room: Nat, n: Nat>(\n\
            t: Table<K, V, homes, room>, slots: Marked<Pair<Pair<Nat, K>, V>, n>, i: Nat,\n\
            fits: t.count + List::used(List::drop(slots.list(), i)) <= room,\n\
        ) → Table<K, V, homes, room> decreases n - i {\n\
            if i < n {\n\
                pour(t.with_slot((Marked::take(slots, i)).fst, slot_fits(t, slots, i, fits)), (Marked::take(slots, i)).snd, i + 1, rest_fits(t, slots, i, fits))\n\
            } else {\n\
                t\n\
            }\n\
        }\n\
        theorem pour_done<K: Hash + Compare, V, homes: Nat, room: Nat>(\n\
            t: Table<K, V, homes, room>, slots: Marked<Pair<Pair<Nat, K>, V>, 0>,\n\
            fits: t.count + List::used(List::drop(slots.list(), 0)) <= room,\n\
        ): pour(t, slots, 0, fits) = t {\n\
            rw(pour_eq(t, slots, 0, fits));\n\
            Refl()\n\
        }\n";
    let dir = std::env::temp_dir().join(format!("heather-decreases-proof-args-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("pour.hthr");
    std::fs::write(&file, src).unwrap();
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_heather"))
        .args(["check", "--allow-axioms", "--root"]).arg(format!("{root}/lib"))
        .arg("--cache").arg(format!("{root}/target/k1-cache"))
        .arg(&file).output().unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    let text = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
    assert!(out.status.success(), "{text}");
}

