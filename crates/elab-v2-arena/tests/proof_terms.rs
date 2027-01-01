#![forbid(unsafe_code)]
//! What the elaborator works out by itself in proof terms: holes that a later
//! part fills, records and pairs that are only known from the outside, and
//! matches on types whose index is a kind.
use heather_elab_v2_arena::Module;
use heather_k1::wire;
use heather_syntax_v2::parse_file;

fn accept(src: &str) { checked_steps(src); }

fn checked_steps(src: &str) -> u64 {
    let mut m = Module::default();
    let mut batch = vec![];
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}\n{src}", ast.errors);
    if let Err(e) = m.extend_with(&ast, |d| batch.push(d)) { panic!("{}\n{src}", e.message) }
    // The small kernel has to agree with everything accepted here.
    let ds = m.reference_batch(0, &batch).unwrap();
    assert_eq!(wire::replay(&wire::encode(&ds).unwrap(), Default::default()).unwrap().len(), m.len());
    m.steps().0
}

const DOT: &str = "struct Dot { at: Nat, name: Nat }\n";
const PAIR: &str = "struct Pair<A, B> { fst: A, snd: B }\n";
const KIND: &str = "inductive Kind { small, large }\n";

#[test]
fn a_later_part_fills_a_hole() {
    accept("theorem t(P: Nat -> Sort, h: P(3)): Sigma(λ (n: Nat) => P(n)) { (_, h) }");
    accept("struct Is(n: Nat) { value: Nat, same: value == n }
        fn double(n: Nat) -> Nat { n + n }
        fn four -> Is(double(2)) { Is::mk(_, Refl()) }
        theorem t: four.value == 4 { Refl() }");
}

#[test]
fn either_endpoint_can_determine_the_argument() {
    let defs = "
        fn zero_at(n: Nat) -> Nat { 0 }
        fn split_at(n: Nat) -> Nat { match n { 0 => 0, _ + 1 => 0 } }
        fn also_split(n: Nat) -> Nat { split_at(n) }
        fn also_zero(n: Nat) -> Nat { 0 }
        theorem from_left(n: Nat): split_at(n) == zero_at(n) {
            match n { 0 => Refl(), _ + 1 => Refl() }
        }
        theorem from_right(n: Nat): zero_at(n) == split_at(n) {
            match n { 0 => Refl(), _ + 1 => Refl() }
        }";
    // The right endpoint identifies n in the first call. In the second,
    // matching the arguments of zero_at suggests 3, which must be undone.
    accept(&format!("{defs}
        theorem informative(n: Nat): also_zero(3) == split_at(n) {{ from_right(_) }}
        theorem recover(n: Nat): also_split(n) == zero_at(3) {{ from_left(_) }}"));
    let bad = format!("{defs}
        theorem wrong(n: Nat): also_split(n) == zero_at(3) {{ from_left(3) }}");
    let e = Module::default().extend_with(&parse_file(&bad), drop).unwrap_err();
    assert_eq!(e.message, "K1 rejected declaration");
}

#[test]
fn a_hole_for_a_type_knows_its_universe() {
    accept("fn any(A: Sort, a: A) -> Nat { 0 }
        fn use_it<A>(a: A) -> Nat { any(_, a) }");
}

#[test]
fn a_record_can_leave_out_its_name() {
    accept(&format!("{DOT}{}", "fn origin -> Dot { _(at = 0, name = 1) }
        theorem t: origin.name == 1 { Refl() }"));
}

#[test]
fn a_hole_can_be_known_by_its_fields() {
    accept(&format!("{DOT}{}", "theorem same({ d: Dot }, P: Nat -> Nat -> Sort, h: P(d.at, d.name)): P(d.at, d.name) { h }
        theorem t(P: Nat -> Nat -> Sort, h: P(3, 4)): P(3, 4) { same(P, h) }"));
    accept(&format!("{DOT}{}", "theorem same({ d: Dot }, P: Dot -> Sort, h: P(d)): P(d) { h }
        theorem t(P: Dot -> Sort, d: Dot, h: P(Dot::mk(d.at, d.name))): P(d) { same(P, h) }"));
}

#[test]
fn a_tuple_is_a_pair_of_the_library() {
    accept(&format!("{PAIR}{}", "fn f(a, b: Nat) -> Pair<Nat, Nat> { (a, b) }
        theorem t(a, b: Nat): f(a, b).snd == b { Refl() }"));
    // Also where nothing says so.
    accept(&format!("{PAIR}{}", "fn first<A>(x: A) -> Nat { 0 }
        fn t -> Nat { first((1, 2)) }"));
}

#[test]
fn a_local_pair_can_share_one_type_parameter() {
    accept("struct Pair<A> { fst: A, snd: A }
        fn p(a, b: Nat) -> Pair<Nat> { let pair := (a, b); pair }
        theorem t: p(1, 2).snd == 2 { Refl() }");
}

#[test]
fn a_local_pair_can_take_its_field_types_in_reverse_order() {
    accept("struct Pair<A, B> { fst: B, snd: A }
        inductive D { here }
        fn p(a: Nat, b: D) -> Pair<D, Nat> { let pair := (a, b); pair }
        theorem t: p(1, D::here).fst == 1 { Refl() }");
}

#[test]
fn a_pair_can_hold_a_value_whose_type_depends_on_a_path() {
    let args = "n: Nat, eq: n == 0, x: J(λ (m: Nat, p: n == m) => Type, Nat, eq)";
    for pair in ["(x, 7)", "Pair::mk(x, 7)"] {
        accept(&format!("{PAIR}
            fn second({args}) -> Nat {{ let pair := {pair}; pair.snd }}
            theorem second_ok: second(0, Refl(), 5) == 7 {{ Refl() }}"));
        for empty in ["Empty", "SEmpty"] {
            accept(&format!("{PAIR}
                fn field(p: {empty}, x: Elim{empty}(λ (_: {empty}) => Type, p)) -> Nat {{
                    let pair := {pair};
                    pair.snd
                }}"));
        }
    }
    // Computing the universe of the transported type does not identify it with Nat.
    let bad = format!("{PAIR}fn wrong({args}) -> Nat {{ let pair := (x, 7); pair.fst }}");
    let ast = parse_file(&bad);
    assert!(ast.errors.is_empty());
    assert!(Module::default().extend_with(&ast, drop).is_err());
}

#[test]
fn a_goal_can_speak_about_a_value_of_one_kind() {
    accept(&format!("{KIND}{}", "inductive Box : Kind -> Sort { little(n: Nat) : Box(Kind::small), big(n: Nat, m: Nat) : Box(Kind::large) }
        theorem t(P: Box(Kind::small) -> Sort, h: (n: Nat) -> P(Box::little(n)), b: Box(Kind::small)): P(b) { match b { little(n) => h(n) } }"));
    // A constructor can take its kind as a field.
    accept(&format!("{KIND}{}", "inductive Reg : Kind -> Sort { any(k: Kind, n: Nat) : Reg(k), wide(n: Nat) : Reg(Kind::large) }
        theorem t(P: Reg(Kind::small) -> Sort, h: (n: Nat) -> P(Reg::any(Kind::small, n)), r: Reg(Kind::small)): P(r) { match r { any(_, n) => h(n) } }"));
}

#[test]
fn a_match_keeps_distant_variables_in_the_right_arm() {
    // The first occurrence of f(n) is under another binder. Only the
    // last of the intervening hypotheses is used, and only on the right.
    for count in [3, 63, 70] {
        let names = (0..count).map(|i| format!("h{i}")).collect::<Vec<_>>().join(", ");
        accept(&format!("inductive Flag {{ yes, no }}
            theorem t(f: Nat -> Flag, n: Nat, P: Flag -> Sort,
                get: (x: Nat) -> P(f(n)), {names}: P(f(n)), left: P(yes) -> Nat, right: P(no) -> Nat): Nat {{
                match f(n) {{ yes => left(get(n)), no => right(h{}) }}
            }}", count - 1));
    }
}

#[test]
fn a_wrong_choice_for_a_hole_costs_little() {
    // `k` is about nested matches. Comparing it with `both(?a, ?b)` fails for
    // the first few ways to fill the holes.
    accept("inductive Flag { yes, no }
        fn both(a, b: Flag) -> Flag { match a { yes => b, no => no } }
        fn flip(a: Flag) -> Flag { match a { yes => no, no => yes } }
        theorem right(a, b: Flag, k: both(a, b) == yes): b == yes {
            match a generalizing (k) { yes => k, no => match b { yes => Refl(), no => k } }
        }
        theorem last(a, b, d: Flag, k: both(both(a, flip(b)), d) == yes): d == yes { right(_, _, k) }
        theorem rest(a, b, c, d: Flag, k: both(a, both(flip(b), both(c, d))) == yes): both(flip(b), both(c, d)) == yes { right(_, _, k) }");
}

#[test]
fn a_record_can_be_taken_apart_in_vain() {
    // `?P(d.at) == (d.at == d.name)` looks solvable once `d` is a pair of
    // variables, but `?P` can't mention `d.name` then. A later argument says
    // what `P` is.
    accept(&format!("{DOT}{}", "struct Is(P: Nat -> Sort) { value: Nat }
        theorem same({ d: Dot }, { P: Nat -> Sort }, h: P(d.at), i: Is(P)): P(d.at) { h }
        theorem t(c, d: Dot, h: d.at == d.name): Is(λ n => n == d.name) -> d.at == d.name { λ i => same(h, i) }
        theorem u(c, d: Dot, h: d.at == d.name, i: Is(λ n => n == d.name)): d.at == d.name { same(h, i) }"));
}

#[test]
fn operators_inside_operators_find_their_instances() {
    // Whose `!` it is becomes known after whose `&&` it is. Until then,
    // `a && !b` in the proof and in the argument only look different.
    accept("inductive Flag { yes, no }
        class Logic<A> { and: A -> A -> A, not: A -> A }
        designation && := Logic::and;
        designation ! := Logic::not;
        fn both(a, b: Flag) -> Flag { match a { yes => b, no => no } }
        fn flip(a: Flag) -> Flag { match a { yes => no, no => yes } }
        instance Logic<Flag> { and := both, not := flip }
        theorem right(a, b: Flag, k: (a && b) == yes): b == yes {
            match a generalizing (k) { yes => k, no => match b { yes => Refl(), no => k } }
        }
        theorem t(a, b, d: Flag, k: ((a && (!b)) && d) == yes): d == yes { right(a && (!b), d, k) }");
}

#[test]
fn chained_instances_resolve_before_unfolding_calls() {
    // A theorem with chained class bounds (`Ext<A>` -> `CMon<A>(op)`) whose
    // statement passes `laws.unit` to a wrapper must match the wrapper's arguments
    // and resolve both instances in one pass instead of unfolding the wrapper.
    accept("class Base<A> { eq: A -> A -> Sort }
        class Ext<A> extends Base<A> { mark: Nat }
        class Mon<A: Base>(op: A -> A -> A) { unit: A }
        class CMon<A: Base>(op: A -> A -> A) extends Mon<A>(op) { tag: Nat }
        fn add_n(a, b: Nat) -> Nat { a + b }
        fn mul_n(a, b: Nat) -> Nat { match a { 0 => 0, _ + 1 with (ih) => b + ih } }
        instance Ext<Nat> { eq := λ a b => a == b, mark := 0 }
        inst fn add_cm -> CMon<Nat>(add_n) { CMon { unit: 0, tag: 0 } }
        inst fn mul_cm -> CMon<Nat>(mul_n) { CMon { unit: 1, tag: 1 } }
        fn deep<A>(k: Nat, op: A -> A -> A, x: A) -> A { match k { 0 => x, _ + 1 with (ih) => op(ih, ih) } }
        fn wrap<A>(op: A -> A -> A, unit: A, f: Nat -> A, x: Nat) -> A { deep(6, op, op(unit, f(x))) }
        theorem flip<A>({ x, y: A }, h: x == y): y == x { h.symm }
        theorem rule<A: Ext>({ op: A -> A -> A }, inst laws: CMon<A>(op), { f: Nat -> A }, x: Nat):
            wrap(op, laws.unit, f, x) == wrap(op, laws.unit, f, x) { Refl() }
        fn target(x: Nat) -> Nat { wrap(λ a b => a + b, 0, λ n => n + 1, x) }
        theorem use_it(x: Nat): target(x) == target(x) { flip(rule(x)) }");
}

#[test]
fn an_instance_can_come_from_the_call_before_projection() {
    let prelude = format!("{DOT}
        class Mark<A> {{ see: A -> Nat }}
        instance Mark<Nat> {{ see := λ x => x }}");
    let steps = checked_steps(&format!("{prelude}
        fn build<A: Mark>(x: A, n: Nat) -> Dot {{
            match n {{
                0 => Dot::mk(x.see(), 0),
                Succ(k) with (ih) => Dot::mk(Succ(ih.at), k),
            }}
        }}
        fn read<A: Mark>({{ x: A }}, y: Nat, h: build(x, 128).at == y) -> Nat {{ x.see() }}
        fn again(x, y: Nat, h: build(x, 128).at == y) -> Nat {{ read(y, h) }}
        theorem found(x, y: Nat, h: build(x, 128).at == y): again(x, y, h) == x {{ Refl() }}"));
    assert!(steps < 10_000, "{steps} steps");

    // The first field can forget x. In that case use z from the last
    // argument, even if the equation first suggested using x.
    let later = |a, b| format!("{prelude}
        struct At<A>(x: A) {{ tag: Nat }}
        fn stamp<A: Mark>(x: A) -> Dot {{ Dot::mk({a}, {b}) }}
        fn read<A: Mark>({{ x: A }}, y: Nat, h: stamp(x).at == y, w: At(x)) -> Nat {{ x.see() }}
        fn again(x, y, z: Nat, h: stamp(x).at == y, w: At(z)) -> Nat {{ read(y, h, w) }}
        theorem found(x, y, z: Nat, h: stamp(x).at == y, w: At(z)): again(x, y, z, h, w) == z {{ Refl() }}");
    accept(&later("0", "x.see()"));
    let wrong = later("x.see()", "0");
    let bad = parse_file(&wrong);
    assert!(bad.errors.is_empty());
    let err = Module::default().extend(&bad).unwrap_err();
    assert!(err.message.contains("type mismatch"), "{}", err.message);
}
