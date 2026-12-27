#![forbid(unsafe_code)]
//! Forms that programs over large data types lean on: constructor names shared
//! between types, matches on several values, recursion under a function field,
//! records that extend records, and operators for a program's own types.
use heather_elab_v2_arena::Module;
use heather_k1::wire;
use heather_syntax_v2::parse_file;

fn run(src: &str) -> Result<Module, String> {
    let mut m = Module::default();
    let mut batch = vec![];
    let ast = parse_file(src);
    if let Some(e) = ast.errors.first() { return Err(format!("{e:?}")) }
    m.extend_with(&ast, |d| batch.push(d)).map_err(|e| e.message)?;
    // The small kernel has to agree with everything accepted here.
    let ds = m.reference_batch(0, &batch).unwrap();
    assert_eq!(wire::replay(&wire::encode(&ds).unwrap(), Default::default()).unwrap().len(), m.len());
    Ok(m)
}

fn accept(src: &str) { if let Err(e) = run(src) { panic!("{e}\n{src}") } }

fn refuse(src: &str, why: &str) {
    let Err(e) = run(src) else { panic!("accepted\n{src}") };
    assert!(e.contains(why), "expected {why:?}, got {e:?}\n{src}");
}

const COLOR: &str = "inductive C { red, green, blue }\n";
const LIST: &str = "inductive L<A> { nil, cons(x: A, xs: L<A>) }\n";
const PROG: &str = "inductive P<A> { ret(a: A), bad, may(d: Nat, rest: P<A>), next(k: Nat -> P<A>) }\n";

#[test]
fn matches_on_several_values() {
    accept(&format!("{COLOR}{}", r#"fn f(a, b: C) -> Nat { match (a, b) { (red, green) => 1, (_, blue) => 2, _ => 3 } }
        theorem t1: f(red, green) == 1 { Refl() }
        theorem t2: f(red, blue) == 2 { Refl() }
        theorem t3: f(green, green) == 3 { Refl() }
        theorem t4(a: C): f(a, blue) == 2 { match a { red => Refl(), green => Refl(), blue => Refl() } }"#));
    accept(&format!("{COLOR}{}", r#"fn f(a, b: C) -> C { match (a, b) { (red, y) => y, (x, blue) => x, (x, y) => b } }
        theorem t1: f(red, green) == green { Refl() }
        theorem t2: f(green, blue) == green { Refl() }
        theorem t3: f(blue, green) == green { Refl() }"#));
    accept(&format!("{COLOR}{}", r#"fn g(a: C) -> C { a }
        fn f(a, b: C) -> Nat { match (g(a), g(b)) { (red, green) => 1, (x, blue) => match x { red => 5, _ => 6 }, _ => 3 } }
        theorem t1: f(red, green) == 1 { Refl() }
        theorem t2: f(blue, blue) == 6 { Refl() }"#));
    accept(&format!("{LIST}{}", r#"struct T { a: Nat, b: Nat }
        fn zip(xs, ys: L<Nat>) -> L<T> { match (xs, ys) { (cons(x, xs), cons(y, ys)) => cons(T { a: x, b: y }, zip(xs, ys)), _ => nil } }
        theorem t: zip(cons(1, cons(2, nil)), cons(3, nil)) == cons(T { a: 1, b: 3 }, nil) { Refl() }"#));
    accept(&format!("{LIST}{}", r#"fn take<A>(n: Nat, xs: L<A>) -> L<A> { match (n, xs) { (Zero, _) => nil, (Succ(n), nil) => nil, (Succ(n), cons(x, xs)) => cons(x, take(n, xs)) } }
        theorem t: take(2, cons(7, cons(8, cons(9, nil)))) == cons(7, cons(8, nil)) { Refl() }"#));
    accept(&format!("{COLOR}{}", r#"fn V(c: C) -> Type { match c { red => Nat, _ => C } }
        fn f(c: C, v: V(c)) -> Nat { match (c, v) { (red, Zero) => 0, (red, n) => n, (green, red) => 7, _ => 9 } }
        theorem t: f(red, 5) == 5 { Refl() }
        theorem u: f(green, red) == 7 { Refl() }
        theorem v: f(blue, red) == 9 { Refl() }"#));
    accept(r#"fn f(a, b: Nat) -> Nat { match (a, b) { (0, 0) => 1, (3, _) => 2, (_, 2) => 5, _ => 0 } }
        theorem t: f(3, 2) == 2 { Refl() }
        theorem u: f(4, 2) == 5 { Refl() }"#);
}

#[test]
fn several_values_are_still_checked() {
    refuse(&format!("{COLOR}{}", r#"fn f(a, b: C) -> Nat { match (a, b) { (_, _) => 1, (red, red) => 2 } }"#), "duplicate arm or unreachable pattern");
    refuse(&format!("{COLOR}{}", r#"fn f(a, b: C) -> Nat { match (a, b) { (red, _) => 1, (_, red) => 2 } }"#), "missing arm");
    // It is enough that one of the values gets smaller.
    accept(&format!("{LIST}{}", r#"fn f(xs, ys: L<Nat>) -> Nat { match (xs, ys) { (cons(_, _), cons(_, r)) => Succ(f(xs, r)), _ => 0 } }
        theorem t(a, b: Nat, xs, ys: L<Nat>): f(cons(a, xs), cons(b, ys)) == Succ(f(cons(a, xs), ys)) { Refl() }"#));
    refuse(&format!("{LIST}{}", r#"fn f(xs, ys: L<Nat>) -> Nat { match (xs, ys) { (cons(_, _), cons(_, r)) => f(xs, ys), _ => 0 } }"#), "None of these gets smaller at each call: `xs`, `ys` and `xs + ys`");
}

#[test]
fn recursion_under_a_function_field() {
    accept(&format!("{PROG}{}", r#"fn bind<A, B>(m: P<A>, f: A -> P<B>) -> P<B> { match m { ret(a) => f(a), bad => bad, may(d, rest) => may(d, bind(rest, f)), next(k) => next(λ b => bind(k(b), f)) } }
        theorem t: bind(next(λ i => ret(i)), λ x => ret(x + 1)) == next(λ i => ret(i + 1)) { Refl() }"#));
    accept(&format!("{PROG}{}", r#"fn up<A>(p: P<A>, left: Nat) -> P<A> { match (p, left) { (next(_), Zero) => bad, (next(k), Succ(left)) => next(λ b => up(k(b), left)), (may(d, rest), left) => may(d, up(rest, left)), (p, _) => p } }
        theorem t: up(next(λ i => ret(i)), 0) == P::bad::<Nat> { Refl() }
        theorem t2: up(next(λ i => ret(i)), 1) == next(λ i => ret(i)) { Refl() }"#));
    accept(&format!("{PROG}{}", r#"fn orl<A>(d: Nat, s, l: P<A>) -> P<A> { match (d, s, l) { (d, bad, bad) => bad, (d, bad, l) => may(d, l), (d, may(o, r), l) => may(o, orl(d, r, l)), (d, next(k), l) => match l { next(j) => next(λ b => orl(d, k(b), j(b))), _ => bad }, (_, s, _) => s } }"#));
    // The recursive call is what it says it is, not whatever the statement needs.
    refuse(&format!("{PROG}{}", r#"fn id2(m: P<Nat>) -> P<Nat> { match m { next(k) => next(λ b => id2(k(b))), p => p } }
        theorem t: id2(next(λ i => ret(i))) == next(λ i => ret(i + 1)) { Refl() }"#), "K1 rejected declaration");
}

#[test]
fn a_last_arm_may_name_the_value() {
    accept(&format!("{PROG}{}", r#"fn f(m: P<Nat>) -> P<Nat> { match m { bad => ret(1), other => other } }
        theorem t: f(bad) == ret(1) { Refl() }
        theorem u: f(ret(5)) == ret(5) { Refl() }"#));
    accept(r#"fn f(n: Nat) -> Nat { match n { 0 => 7, 2 => 9, other => other } }
        theorem t: f(2) == 9 { Refl() }
        theorem u: f(5) == 5 { Refl() }
        fn g(a: Nat) -> Nat { match Succ(a) { 1 => 7, other => other } }
        theorem v(a: Nat): g(Succ(a)) == Succ(Succ(a)) { Refl() }"#);
    refuse(&format!("{COLOR}fn f(a: C) -> C {{ match a {{ other => other, red => a }} }}"), "missing arm");
}

#[test]
fn constructors_with_shared_names() {
    const SIZES: &str = "inductive S { b8, b16 }\ninductive T { b16, b32 }\n";
    accept(&format!("{SIZES}{}", r#"
        fn up(s: S) -> T { match s { b8 => T::b32, b16 => T::b16 } }
        fn down(t: T) -> S { match t { b16 => b16, b32 => b8 } }
        theorem t: up(S::b16) == T::b16 { Refl() }
        theorem u: down(up(S::b8)) == S::b8 { Refl() }"#));
    // With nothing to say which type is meant, the bare name is refused.
    refuse(&format!("{SIZES}theorem t: b16 == b16 {{ Refl() }}"), "unknown name `b16`");
    refuse(&format!("{SIZES}fn f -> S {{ T::b16 }}"), "type mismatch");
    refuse(&format!("{SIZES}fn f -> S {{ S::b32 }}"), "S::b32");
}

const RECORDS: &str = "struct User { a: Nat, b: Nat }
    struct Sys { cpl: Nat }
    record Regs extends User as user, Sys as system { other: Nat }
    record Cpu extends Regs as regs { id: Nat }\n";

#[test]
fn records_extend_records() {
    accept(&format!("{RECORDS}{}", r#"
        fn cpl(c: Cpu) -> Nat { c.cpl }
        fn regs(c: Cpu) -> Regs { c }
        fn mk(u: User, s: Sys) -> Regs { Regs { user: u, system: s, other: 3 } }
        fn set(c: Cpu) -> Cpu { c with { a = Succ(c.a), id = 4, cpl = 7 } }
        theorem t1(c: Cpu): set(c).cpl == 7 { Refl() }
        theorem t2(c: Cpu): set(c).a == Succ(c.a) { Refl() }
        theorem t3(c: Cpu): set(c).b == c.b { Refl() }
        theorem t4(c: Cpu): set(c).other == c.other { Refl() }
        theorem t5(u: User, s: Sys): mk(u, s).cpl == s.cpl { Refl() }"#));
    let bad = |f: &str, why: &str| refuse(&format!("{RECORDS}{f}"), why);
    bad("fn f(c: Cpu) -> Cpu { c with { foo = 1 } }", "unknown update field `foo`");
    bad("fn f(c: Cpu) -> Cpu { c with { cpl = 1, cpl = 2 } }", "duplicate update field `cpl`");
    bad("fn f(r: Regs, s: Sys) -> Regs { r with { system = s, cpl = 2 } }", "`cpl` is part of `system`");
    bad("fn f(u: User) -> Regs { Regs { user: u, other: 3 } }", "missing required field `system`");
    bad("fn f(c: Cpu) -> Nat { c.foo }", "unknown field or method `foo`");
    bad("theorem f(c: Cpu): (c with { cpl = 2 }).cpl == 3 { Refl() }", "K1 rejected declaration");
    bad("record Z extends Nat as n { a: Nat }", "a parent must be a record or a class");
}

#[test]
fn operators_for_a_programs_own_types() {
    const OPS: &str = "inductive B { off, on }
        fn both(a, b: B) -> B { match a { off => off, on => b } }
        fn either(a, b: B) -> B { match a { off => b, on => on } }
        fn differ(a, b: B) -> B { match (a, b) { (off, b) => b, (on, off) => on, (on, on) => off } }
        class Bits<A> { band: A -> A -> A, bor: A -> A -> A, bxor: A -> A -> A, shl: A -> Nat -> A, shr: A -> Nat -> A }
        class Divide<A> { div: A -> A -> A, rem: A -> A -> A }
        designation & := Bits::band; designation | := Bits::bor; designation ⊕ := Bits::bxor;
        designation << := Bits::shl; designation >> := Bits::shr;
        designation / := Divide::div; designation % := Divide::rem;
        instance Bits<B> { band := both, bor := either, bxor := differ, shl := λ a n => off, shr := λ a n => a }
        instance Divide<B> { div := λ a b => a, rem := λ a b => b }\n";
    accept(&format!("{OPS}{}", r#"
        theorem t1: (on & off) == off { Refl() }
        theorem t2: (on | off) == on { Refl() }
        theorem t3: (on ⊕ on) == off { Refl() }
        theorem t4: (on << 3) == off { Refl() }
        theorem t5: (on >> 3) == on { Refl() }
        theorem t6: (on / off) == on { Refl() }
        theorem t7: (on % off) == off { Refl() }"#));
    refuse(&format!("{OPS}fn f(a: Nat) -> Nat {{ a & a }}"), "no instance");
    refuse("fn f(a: Nat) -> Nat { a & a }", "`&` has no meaning on `Nat`");
}

#[test]
fn if_infers_its_type() {
    accept(&format!("inductive Bool {{ false, true }}\n{}", r#"
        fn f(b: Bool) -> Nat { let n = if b { 1 } else { 2 }; n + 1 }
        theorem t: f(true) == 2 { Refl() }
        theorem u: f(false) == 3 { Refl() }"#));
    refuse("inductive Bool { false, true } fn f(b: Bool) -> Nat { let n = if b { 1 } else { true }; 3 }", "type mismatch");
}

#[test]
fn an_actions_type_picks_its_bind() {
    const TWO: &str = r#"struct Box<A> { val: A }
        struct Tag<A> { val: A, tag: Nat }
        fn bind(a, b: Nat) -> Nat { a }
        namespace Box { fn bind<A, B>(m: Box<A>, f: A -> Box<B>) -> Box<B> { f(m.val) } fn one -> Box<Nat> { Box::mk(1) } }
        namespace Tag { fn bind<A, B>(m: Tag<A>, f: A -> Tag<B>) -> Tag<B> { Tag::mk(f(m.val).val, Succ(m.tag)) } fn two -> Tag<Nat> { Tag::mk(2, 0) } }"#;
    accept(&format!("{TWO}{}", r#"
        fn f -> Box<Nat> { let x <- Box::one; Box::mk(Succ(x)) }
        fn g -> Tag<Nat> { let x <- Tag::two; let y <- Tag::two; Tag::mk(Succ(y), 0) }
        fn h(m: Tag<Nat>) -> Tag<Nat> { let x <- m; Tag::two }
        theorem t: f == Box::mk(2) { Refl() }
        theorem u: g.tag == 1 { Refl() }
        theorem v(m: Tag<Nat>): h(m).tag == Succ(m.tag) { Refl() }"#));
    // A `bind` declared nearer still wins.
    accept(&format!("{TWO}{}", r#"
        namespace Mine {
            fn bind<A, B>(m: Box<A>, f: A -> Box<B>) -> Nat { 7 }
            fn k -> Nat { let x <- Box::one; Box::mk(x) }
        }
        theorem t: Mine::k == 7 { Refl() }"#));
    // One that takes something else has nothing to do with the action.
    accept(&format!("{TWO}{}", r#"
        namespace Laws {
            theorem bind(a: Nat, h: a == 1): a == 1 { h }
            theorem k: { let x <- Box::one; Box::mk(Succ(x)) } == Box::mk(2) { Refl() }
        }"#));
    refuse(&format!("{TWO} fn f -> Box<Nat> {{ let x <- 3; Box::mk(x) }}"), "expected function");
}

#[test]
fn arguments_wait_for_their_types() {
    const MAP: &str = "inductive L<A> { nil, cons(x: A, xs: L<A>) } struct P { a: Nat, b: Nat }
        fn map<A, B>(f: A -> B, xs: L<A>) -> L<B> { match xs { nil => nil, cons(x, r) => cons(f(x), map(f, r)) } }
        fn compose<A, B, C>(f: A -> B, g: B -> C) -> A -> C { λ x => g(f(x)) }\n";
    accept(&format!("{MAP}{}", r#"
        fn firsts(xs: L<P>) -> L<Nat> { map(λ x => x.a, xs) }
        fn reset(xs: L<P>) -> L<P> { map(λ x => x with { a = 3 }, xs) }
        fn later -> L<P> -> L<Nat> { map(λ x => x.b) }
        fn both(xs: L<P>) -> Nat { let ys = map(λ x => x.a, xs); 3 }
        fn chain -> P -> Nat { compose(λ (p: P) => p.a, λ n => Succ(n)) }
        theorem t: firsts(cons(P::mk(4, 5), nil)) == cons(4, nil) { Refl() }
        theorem u: reset(cons(P::mk(4, 5), nil)) == cons(P::mk(3, 5), nil) { Refl() }
        theorem v: chain(P::mk(4, 5)) == 5 { Refl() }"#));
    refuse(&format!("{MAP} fn f(xs: L<P>) -> L<Nat> {{ map(λ x => x.c, xs) }}"), "unknown field or method `c`");
    refuse(&format!("{MAP} fn f(xs: L<P>) -> L<Nat> {{ map(λ x => x, xs) }}"), "type mismatch");
    refuse(&format!("{MAP} fn f -> Nat {{ let g = compose(λ x => x, λ y => y); 3 }}"), "unsolved universe");
}

#[test]
fn an_underscore_argument_is_inferred() {
    const VEC: &str = "inductive V: Nat -> Sort { VNil: V(0), VCons(n: Nat, x: Nat, xs: V(n)): V(Succ(n)) }
        fn len(n: Nat, v: V(n)) -> Nat { n }\n";
    accept(&format!("{VEC}{}", r#"
        fn one -> V(1) { VCons(_, 7, VNil) }
        theorem t: one == VCons(0, 7, VNil) { Refl() }
        theorem u: len(_, one) == 1 { Refl() }"#));
    refuse(&format!("{VEC} fn pick(a, b: Nat) -> Nat {{ a }} fn f -> Nat {{ pick(1, _) }}"), "unsolved hole `_`");
}

#[test]
fn instances_see_through_aliases() {
    accept(r#"inductive O<A> { none, some(x: A) }
        inductive W: Nat -> Sort { mk(n: Nat): W(n) }
        fn Byte -> Sort { W(8) }
        class Size<A> { size: A -> Nat }
        fn size<A>(inst d: Size<A>, x: A) -> Nat { d.size(x) }
        instance({ n: Nat }) Size<W(n)> { size := λ x => n }
        fn sizeO<A>(inst d: Size<A>, x: O<A>) -> Nat { match x { none => 0, some(y) => size(y) } }
        instance<A>(inst d: Size<A>) Size<O<A>> { size := sizeO }
        fn f(x: O<Byte>) -> Nat { size(x) }
        theorem t(b: Byte): f(some(b)) == 8 { Refl() }"#);
    // Going round in a circle is still refused.
    refuse(r#"class Size<A> { size: A -> Nat }
        fn size<A>(inst d: Size<A>, x: A) -> Nat { d.size(x) }
        fn Alias(A: Sort) -> Sort { A }
        fn again<A>(inst d: Size<Alias(A)>, x: A) -> Nat { 0 }
        instance<A>(inst d: Size<Alias(A)>) Size<A> { size := again }
        inductive One { one }
        fn f -> Nat { size(one) }"#, "no instance");
}

#[test]
fn actions_inside_an_expression_run_first() {
    // Every action logs its number, so the log shows the order they ran in.
    const LOG: &str = r#"inductive L { nil, cons(x: Nat, xs: L) }
        struct Out<A> { val: A, log: L }
        inductive Sem<A> { run(f: L -> Out<A>) }
        inductive Two { one, two }
        namespace Sem {
            fn go<A>(m: Sem<A>, s: L) -> Out<A> { match m { run(f) => f(s) } }
            fn pure<A>(a: A) -> Sem<A> { run(λ s => Out::mk(a, s)) }
            fn bind<A, B>(m: Sem<A>, f: A -> Sem<B>) -> Sem<B> { run(λ s => go(f(go(m, s).val), go(m, s).log)) }
            fn say(n: Nat) -> Sem<Nat> { run(λ s => Out::mk(n, cons(n, s))) }
            fn pick(n: Nat) -> Sem<Out<Nat>> { pure(Out::mk(n, nil)) }
        }
        fn sum(a, b: Nat) -> Nat { match a { 0 => b, Succ(k) => Succ(sum(k, b)) } }"#;
    accept(&format!("{LOG}\n{}", r#"
        fn f -> Sem<Nat> { Sem::pure(sum((<- Sem::say(1)), (<- Sem::say(2)))) }
        theorem in_order: Sem::go(f, nil) == Out::mk(3, cons(2, cons(1, nil))) { Refl() }
        fn g -> Sem<Nat> { let x = (<- Sem::say(1)); <- Sem::say(5); let y <- Sem::say(Succ((<- Sem::say(x)))); Sem::pure(y) }
        theorem statements: Sem::go(g, nil) == Out::mk(2, cons(2, cons(1, cons(5, cons(1, nil))))) { Refl() }
        fn h(t: Two) -> Sem<Nat> { match t { one => Sem::pure((<- Sem::say(1))), two => Sem::say(Succ((<- Sem::say(3)))) } }
        theorem only_its_arm: Sem::go(h(one), nil) == Out::mk(1, cons(1, nil)) { Refl() }
        fn k -> Sem<Nat> { Sem::pure((<- Sem::pick((<- Sem::say(4)))).val) }
        theorem inside_out: Sem::go(k, nil) == Out::mk(4, cons(4, nil)) { Refl() }
        fn l -> Sem<Nat> { Sem::bind(Sem::say(1), λ x => Sem::pure((<- Sem::say(x)))) }
        theorem under_a_lambda: Sem::go(l, nil) == Out::mk(1, cons(1, cons(1, nil))) { Refl() }"#));
    refuse(&format!("{LOG}\nfn f -> Nat {{ Succ((<- Sem::say(1))) }}"), "type mismatch");
    refuse("axiom a: f((<- b));", "a block, arm or lambda around this action");
    refuse("fn f -> M { while (<- c) { g; } x }", "a loop condition without actions");
}

const SIZED: &str = "inductive Pair<A, B> { both(a: A, b: B) }
    inductive Size { b8, b16 }
    inductive Reg: Size -> Sort { low(sz: Size, r: Nat): Reg(sz), high(r: Nat): Reg(Size::b8) }
    inductive Sem<A> { run(a: A) }
    namespace Sem {
        fn pure<A>(a: A) -> Sem<A> { run(a) }
        fn bind<A, B>(m: Sem<A>, f: A -> Sem<B>) -> Sem<B> { match m { run(a) => f(a) } }
    }
    fn sum(a, b: Nat) -> Nat { match a { 0 => b, Succ(k) => Succ(sum(k, b)) } }\n";

#[test]
fn the_expected_type_picks_the_constructor() {
    accept("inductive Size { b8, b16 }
        inductive Wide { b16, b32 }
        namespace Wide {
            fn size(x: Wide) -> Size { match x { b16 => b16, b32 => b8 } }
            fn same(x: Wide) -> Wide { match x { b16 => b16, b32 => b32 } }
        }
        theorem t: Wide::size(Wide::b16) == Size::b16 { Refl() }");
    refuse("inductive Size { b8, b16 } inductive Wide { b16, b32 } fn f -> Size { b32 }", "type mismatch");
}

/// `Refl()` could match the two sides by taking `v` and `w` to be the same. The
/// goal says that they differ, however deep the proof is.
#[test]
fn reflexivity_waits_for_the_goal() {
    let source = "
        struct V { a: Nat -> Nat, b: Nat, c: Nat }
        struct H(v: V, w: V) { x: (r: Nat) -> Id(Nat, v.a(r), w.a(r)), z: Id(Nat, v.c, w.c) }
        struct Both<P, Q> { left: P, right: Q }
        fn set(v: V) -> V { v with { b = Succ(v.b) } }
        fn under_a_binder(v: V) -> H(v, set(v)) { H(x = λ _ => Refl(), z = Refl()) }
        fn inside_another(v: V) -> Both<H(v, set(v)), Id(Nat, v.c, (set(v)).c)> { Both(left = H(x = λ _ => Refl(), z = Refl()), right = Refl()) }
    ";
    accept(source);
    refuse(&source.replace("b = Succ(v.b)", "c = Succ(v.c)"), "K1 rejected declaration");
}

#[test]
fn arguments_wait_for_the_type_they_need() {
    // `_` in the inner call is only known from the result type.
    accept(&format!("{SIZED}{}", "
        fn f(sz: Size) -> Sem<Reg(sz)> { Sem::pure(Reg::low(_, 3)) }
        fn g(sz: Size, m: Sem<Nat>) -> Sem<Reg(sz)> { Sem::pure(Reg::low(_, (<- m))) }
        fn i<A>(x: A) -> Pair<A, Nat> { both(x, 3) }
        fn h(sz: Size) -> Pair<Reg(sz), Nat> { i(Reg::low(_, 3)) }
        theorem t(sz: Size): h(sz) == both(Reg::low(sz, 3), 3) { Refl() }"));
    // Waiting doesn't hide an error, or a hole that nothing fills.
    refuse(&format!("{SIZED}fn f(sz: Size) -> Sem<Reg(sz)> {{ Sem::pure(Reg::low(_, Size::b8)) }}"), "type mismatch");
    refuse(&format!("{SIZED}fn i<A>(x: A) -> Nat {{ 0 }} fn f -> Nat {{ i(Reg::low(_, 3)) }}"), "hole");
}

#[test]
fn a_lambda_may_ignore_several_arguments() {
    accept("fn k(f: Nat -> Nat -> Nat) -> Nat { f(1, 2) }
        theorem t: k(λ _ _ => 7) == 7 { Refl() }");
}

const REQUESTS: &str = "inductive Unit { tt }
    inductive Bool { true, false }
    fn sum(a, b: Nat) -> Nat { match a { 0 => b, Succ(k) => Succ(sum(k, b)) } }
    inductive Req { any(bound: Nat), flag(b: Bool), done }
    fn Ans(q: Req) -> Sort { match q { any(_) => Nat, flag(_) => Bool, done => Unit } }
    inductive Prog<A> { ret(a: A), ask(q: Req, k: Ans(q) -> Prog<A>) }\n";

/// Splitting `q` tells what the answer that `k` takes is.
#[test]
fn a_split_reaches_the_types_of_other_fields() {
    accept(&format!("{REQUESTS}{}", "
        fn count(t: Prog<Nat>) -> Nat { match t {
            ask(any(n), k) => sum(n, count(k(n))), ask(flag(b), k) => count(k(b)),
            ask(done, k) => Succ(count(k(tt))), ret(x) => x } }
        theorem counts: count(ask(any(3), λ (a: Nat) => ask(flag(true), λ (b: Bool) => ask(done, λ (u: Unit) =>
            match b { true => ret(a), false => ret(0) })))) == 7 { Refl() }
        fn go<A>(t: Prog<A>) -> Prog<A> { match t {
            ask(flag(b), k) => ask(flag(b), λ a => go(k(a))), ask(q, k) => ask(q, λ a => go(k(a))), ret(x) => ret(x) } }
        fn first(q: Req) -> Prog<Ans(q)> { match q { any(n) => ret(n), _ => ask(q, λ x => ret(x)) } }"));
    refuse(&format!("{REQUESTS}fn f(t: Prog<Nat>) -> Nat {{ match t {{ ask(flag(_), k) => f(k(3)), _ => 0 }} }}"), "type mismatch");
}

#[test]
fn a_later_row_keeps_the_value_it_names() {
    let sized = |arms: &str| format!("inductive Size {{ b8, b16 }}
        inductive Reg: Size -> Sort {{ low(sz: Size, n: Nat): Reg(sz), high(n: Nat): Reg(b8) }}
        inductive Source(sz: Size) {{ reg(r: Reg(sz)), mem(a: Nat), imm(v: Nat) }}
        inductive Two(sz: Size) {{ reg(left: Reg(sz), right: Source(sz)), mem(left: Nat, right: Source(sz)) }}
        fn code(sz: Size, r: Reg(sz)) -> Nat {{ match r {{ low(_, n) => n, high(n) => Succ(n) }} }}
        fn f(sz: Size, y: Two(sz)) -> Nat {{ match y {{ {arms} }} }}
        theorem t: f(b8, Two::reg(high(3), Source::imm(0))) == 4 {{ Refl() }}");
    for arms in [
        "reg(low(_, r), mem(a)) => r, reg(r, imm(v)) => code(sz, r), _ => 0",
        "reg(low(_, r), mem(a)) => r, reg(r, _) => code(sz, r), _ => 0",
        "reg(r, _) => code(sz, r), _ => 0",
    ] { accept(&sized(arms)); }
}

#[test]
fn impossible_sizes_need_no_arm() {
    let sized = "inductive Size { b8, b16, b32 }
        inductive Reg: Size -> Sort { low(sz: Size, n: Nat): Reg(sz), high(n: Nat): Reg(b8), wide(n: Nat): Reg(b32) }\n";
    accept(&format!("{sized}{}", "
        fn a(x: Reg(b16)) -> Nat { match x { low(_, n) => n } }
        fn b(x: Reg(b32)) -> Nat { match x { low(_, n) => n, wide(n) => Succ(n) } }
        theorem t: b(wide(3)) == 4 { Refl() }"));
    // `high` is possible here.
    refuse(&format!("{sized}fn c(x: Reg(b8)) -> Nat {{ match x {{ low(_, n) => n }} }}"), "missing arm");
}

/// Recursion may go to a part of a part, also through a function field.
#[test]
fn recursion_on_parts_of_parts() {
    let types = "inductive List<A> { nil, cons(head: A, tail: List<A>) }
        inductive Two<A> { both(a, b: A) }
        inductive Tree { leaf, node(l, r: Tree), many(k: Nat -> Tree) }
        fn sum(a, b: Nat) -> Nat { match a { 0 => b, Succ(k) => Succ(sum(k, b)) } }\n";
    accept(&format!("{types}{}", "
        fn pairs<A>(x: List<A>) -> List<Two<A>> { match x { cons(a, cons(b, rest)) => cons(both(a, b), pairs(rest)), _ => nil } }
        theorem step<A>(a, b: A, rest: List<A>): pairs(cons(a, cons(b, rest))) == cons(both(a, b), pairs(rest)) { Refl() }
        fn fib(n: Nat) -> Nat { match n { Zero => 0, Succ(Zero) => 1, Succ(Succ(k)) => sum(fib(k), fib(Succ(k))) } }
        theorem f: fib(7) == 13 { Refl() }
        fn count(acc: Nat, t: Tree) -> Nat { match t {
            node(node(a, b), many(k)) => sum(count(1, a), sum(count(acc, b), count(7, k(3)))),
            node(_, r) => count(acc, r), many(k) => count(acc, k(acc)), leaf => acc } }
        theorem c: count(5, node(node(leaf, leaf), many(λ n => leaf))) == 13 { Refl() }"));
    // This list isn't a part, but it is shorter.
    accept(&format!("{types}fn shorter(x: List<Nat>) -> Nat {{ match x {{ cons(a, cons(b, rest)) => shorter(cons(a, rest)), _ => 0 }} }}"));
    refuse(&format!("{types}fn wrong(x: List<Nat>) -> Nat {{ match x {{ cons(a, cons(b, rest)) => wrong(cons(a, cons(a, rest))), _ => 0 }} }}"),
        "nothing shows that the recursion ends. `x` doesn't get smaller at each call");
}

const LOGIC: &str = "struct And<P, Q> { left: P, right: Q } inductive Or<P, Q> { inl(p: P), inr(q: Q) }
    struct Iff<P, Q> { mp: P -> Q, mpr: Q -> P }\n";

#[test]
fn connectives_join_propositions() {
    accept(&format!("{LOGIC}
        fn swap(P, Q: Sort, h: P ∧ Q) -> Q ∧ P {{ And {{ left: h.right, right: h.left }} }}
        fn left(P, Q, R: Sort, h: P ∧ Q ∨ R) -> Or<And<P, Q>, R> {{ h }}
        fn chain(P, Q, R: Sort, h: P ∧ Q ∧ R) -> Q {{ h.right.left }}
        fn there(P, Q: Sort, h: P ↔ Q, p: P) -> Q {{ h.mp(p) }}
        fn weaker(P, Q, R: Sort, h: P ∨ Q ↔ R) -> Iff<Or<P, Q>, R> {{ h }}"));
    accept(&format!("{LOGIC}inductive Bool {{ false, true }} fn f(a, b: Bool) -> Sort {{ a = b ∧ b = a }}"));
    accept(&format!("{LOGIC}inductive Bool {{ false, true }} fn f(a, b: Bool) -> Sort {{ a ∧ b }} fn g(a: Bool, h: f(a, a)) -> a = true {{ h.left }}"));
    refuse(&format!("{LOGIC}fn f(a, b: Nat) -> Sort {{ a ∧ b }}"), "joins propositions");
    refuse("fn f(P, Q: Sort) -> Sort { P ∧ Q }", "needs `And`");
}

const FIELD: &str = "class Field<K> { zero as 0: K, one as 1: K, neg as -: K -> K, add as +: K -> K -> K, mul as *: K -> K -> K,
    same as ≈: K -> K -> Sort, lt as <: K -> K -> Sort, le as <=: K -> K -> Sort, refl: (x: K) -> same(x, x) }\n";

#[test]
fn a_class_gives_operators_a_meaning() {
    accept(&format!("{FIELD}
        theorem a<K: Field>(x, y: K): x + y ≈ K.add(x, y) {{ K.refl(x + y) }}
        theorem b<K: Field>(x, y: K, h: 0 < x): K.lt(K.zero, x) {{ h }}
        theorem c<K: Field>(x, y: K, h: y > x): x < y {{ h }}
        theorem d<K: Field>(x, y: K): x - y ≈ x + -y {{ K.refl(_) }}
        theorem e<K: Field>(x: K, h: 1 <= x * x): K.le(K.one, K.mul(x, x)) {{ h }}
        theorem f<K: Field>(f, g: K -> K, x: K): (λ (y: K) => f(y) + g(y))(x) ≈ f(x) + g(x) {{ K.refl(_) }}"));
    // Two classes can share an operator, and the innermost one in scope wins.
    accept(&format!("{FIELD}class Join<J> {{ join as +: J -> J -> J }}
        fn a<K: Field, J: Join>(x: K, s: J) -> J {{ let y := x + x; s + s }}
        theorem b<K: Field>(j: Join<K>, x: K): (x + x) == j.join(x, x) {{ Refl() }}"));
    // A class passes its operators on to those that extend it.
    accept(&format!("{FIELD}class Ring<K> extends Field<K> {{ two: K }}
        theorem a<K: Ring>(x: K): (x + K.two) == K.add(x, K.two) {{ Refl() }}"));
}

#[test]
fn an_instance_gives_operators_a_meaning() {
    let bit = "inductive Bit { off, on } fn xor(a, b: Bit) -> Bit { match a { off => b, on => match b { off => on, on => off } } }
        class Sum<K> { zero as 0: K, add as +: K -> K -> K } instance Sum<Bit> { zero := off, add := xor }\n";
    accept(&format!("{bit}theorem a(x: Bit): (0 + x) == xor(off, x) {{ Refl() }} theorem b: (on + on) == off {{ Refl() }}"));
    let other = "class Meet<K> { meet as +: K -> K -> K }";
    accept(&format!("{bit}{other} instance Meet<Bit> {{ meet := xor }} fn a(x: Bit) -> Bit {{ x + x }}"));
    refuse(&format!("{bit}{other} instance Meet<Bit> {{ meet := λ x y => x }} fn a(x: Bit) -> Bit {{ x + x }}"), "`+` has two meanings on `Bit`, one from this file and one from this file, and they aren't equal by computing");
    refuse(&format!("{bit}inductive Other {{ o }} fn a(x: Other) -> Other {{ x + x }}"), "no class gives `+` a meaning for `Other`");
    refuse(&format!("{bit}fn a(x: Bit) -> Sort {{ x ≈ x }}"), "no class gives");
}

#[test]
fn a_class_declares_operators_it_can_have() {
    refuse("class C<K> { add as +: K -> K }", "a different number of values");
    refuse("class C<K> { a as +: K -> K -> K, b as +: K -> K -> K }", "another field already has this operator");
    refuse("class C<K, L> { add as +: K -> L -> K }", "one type parameter");
    refuse("struct C<K> { add as +: K -> K -> K }", "only a class");
    refuse("class C<K> { and as &&: K -> K -> K }", "can't give this operator a meaning");
}

#[test]
fn numbers_take_the_type_of_the_other_side() {
    accept(&format!("{FIELD}
        fn half<K: Field>(x: K) -> K {{ x }}
        theorem a<K: Field>({{ x: K }}, h: 0 < half(x)): K.lt(0, x) {{ h }}
        theorem b<K: Field>(x: K): -1 * x ≈ K.mul(K.neg(K.one), x) {{ K.refl(_) }}
        theorem c<K: Field>(f: K -> K, h: f(-1) ≈ 0): f(K.neg(K.one)) ≈ 0 {{ h }}"));
}

/// A theorem about any class with an operation, used where the goal names the
/// function that the instance gives for it.
#[test]
fn a_general_theorem_fits_the_functions_an_instance_names() {
    let ring = "class Add<A> { add as +: A -> A -> A }
        class Magma<A> extends Add<A> { law: ∀ x, y: A, x + y == x + y }
        theorem keep<K: Magma>({ x, y, z: K }, h: x + y == z): x + y == z { h }
        fn f(a, b: Nat) -> Nat { match a { 0 => b, Succ(n) => Succ(f(n, b)) } }
        fn g(a, b: Nat) -> Nat { match a { 0 => 0, Succ(n) => Succ(g(n, b)) } }
        inst fn natMagma -> Magma<Nat> { Magma::mk(Add::mk(f), λ x y => Refl()) }";
    accept(&format!("{ring}
        theorem at(x, y, z: Nat, h: f(x, y) == z): f(x, y) == z {{ keep(h) }}"));
    refuse(&format!("{ring}
        theorem at(x, y, z: Nat, h: f(x, y) == z): g(x, y) == z {{ keep(h) }}"), "type mismatch");
}

const RING: &str = "class Setoid<A> {
        same as ≈: A -> A -> Sort,
        symm: ∀ { x, y: A }, x ≈ y -> y ≈ x,
        trans: ∀ { x, y, z: A }, x ≈ y -> y ≈ z -> x ≈ z,
    }
    class Ring<A> extends Setoid<A> {
        zero as 0: A, neg as -: A -> A, add as +: A -> A -> A,
        add_comm: ∀ x, y: A, x + y ≈ y + x,
        zero_add: ∀ x: A, 0 + x ≈ x,
        neg_add: ∀ x: A, -x + x ≈ 0,
    }\n";

/// The laws of a class are written with its own operators and its parent's,
/// and a law leaves out the arguments that its field puts in braces.
#[test]
fn class_laws_use_the_operators_of_the_class() {
    accept(&format!("{RING}
        theorem add_zero<K: Ring>(x: K): x + 0 ≈ x {{ K.trans(K.add_comm(x, 0), K.zero_add(x)) }}
        theorem add_neg<K: Ring>(x: K): x + -x ≈ 0 {{ K.trans(K.add_comm(x, -x), K.neg_add(x)) }}
        theorem back<K: Ring>({{ x, y: K }}, h: x ≈ y): y ≈ x {{ K.symm(h) }}
        theorem same<K: Ring>(x: K): K.add(x, 0) == x + 0 {{ Refl() }}"));
    refuse(&format!("{RING}theorem bad<K: Ring>(x: K): x ≈ x + 0 {{ K.zero_add(x) }}"), "type mismatch");
    refuse(&format!("{RING}theorem bad<K: Ring>({{ x, y: K }}, h: x ≈ y): y ≈ x {{ K.symm(x, y, h) }}"), "expected function");
}

const TWO: &str = "inst fn nats -> Ring<Nat> { Ring {
        same: λ x y => Nat, symm: λ x y h => 0, trans: λ x y z h g => 0,
        zero: 5, neg: λ x => x, add: λ x y => x, add_comm: λ x y => 0, zero_add: λ x => 0, neg_add: λ x => 0,
    } }\n";

/// A literal of a class gives the fields of its parents too.
#[test]
fn a_class_literal_gives_inherited_fields() {
    accept(&format!("{RING}{TWO}theorem at: nats.zero == 5 {{ Refl() }} theorem up: nats.add(4, 5) == 4 {{ Refl() }}"));
    let bad = |from: &str, to: &str, why: &str| refuse(&format!("{RING}{}", TWO.replace(from, to)), why);
    bad("zero: 5,", "zero: 5, one: 1,", "unknown field `one`");
    bad("zero: 5,", "", "missing required field `zero`");
    bad("same: λ x y => Nat, ", "", "missing required field `same`");
    bad("zero: 5,", "zero: 5, zero: 6,", "duplicate field `zero`");
    accept(&format!("{RECORDS}fn all -> Cpu {{ Cpu {{ a: 1, b: 2, cpl: 3, other: 4, id: 5 }} }}
        theorem same: all.cpl == 3 {{ Refl() }}
        fn some(u: User) -> Regs {{ Regs {{ user: u, cpl: 3, other: 4 }} }}"));
    refuse(&format!("{RECORDS}fn f(u: User) -> Regs {{ Regs {{ user: u, a: 1, cpl: 3, other: 4 }} }}"), "`a` is part of `user`");
}

const PARTS: &str = "class Setoid<A> { same as ≈: A -> A -> Sort, refl: ∀ x: A, x ≈ x, symm: ∀ { x, y: A }, x ≈ y -> y ≈ x, trans: ∀ { x, y, z: A }, x ≈ y -> y ≈ z -> x ≈ z }
    class Sum<A: Setoid> { zero as 0: A, add as +: A -> A -> A, zero_add: ∀ x: A, 0 + x ≈ x }
    class Product<A: Setoid> { one as 1: A, mul as *: A -> A -> A, one_mul: ∀ x: A, 1 * x ≈ x }
    class Order<A: Setoid> { lt as <: A -> A -> Sort, lt_congr: ∀ { x, x2, y, y2: A }, x < y -> x ≈ x2 -> y ≈ y2 -> x2 < y2 }
    class Semi<A> extends Setoid<A>, Sum<A>, Product<A> { mul_add: ∀ x, y, z: A, x * (y + z) ≈ x * y + x * z }
    class Ordered<A> extends Semi<A>, Order<A> { pos: (0: A) < 1 }
    theorem raise<K: Order>({ x, y, z: K }, h: x < y, e: y ≈ z): x < z { K.lt_congr(h, K.refl(x), e) }\n";

/// Two bounds can need classes where one is the other with more laws. Both then
/// speak about one `<=`, whichever is written first.
#[test]
fn bounds_share_what_they_need_in_any_order() {
    let orders = "class Setoid<A> { same as ≈: A -> A -> Sort }
        class Pre<A> { le as <=: A -> A -> Sort }
        class Part<A: Setoid> extends Pre<A> { anti: ∀ { x, y: A }, x <= y -> y <= x -> x ≈ y }
        class Full<A: Setoid> extends Part<A> { either: A -> A -> A }
        class Join<A: Part> { join: A -> A -> A, left: ∀ x, y: A, x <= join(x, y) }
        class Low<A: Pre> { low: A, low_le: ∀ x: A, low <= x }\n";
    for bounds in ["Join + Low", "Low + Join", "Low + Part + Join", "Join + Low + Full", "Low + Full + Join"] {
        accept(&format!("{orders}
            theorem lowest<K: {bounds}>(x: K, h: x <= K.low): x ≈ K.low {{ K.anti(h, K.low_le(x)) }}
            theorem above<K: {bounds}>(x: K, h: K.join(K.low, x) <= K.low): K.low ≈ K.join(K.low, x) {{ K.anti(K.left(K.low, x), h) }}"));
    }
    // Two that have nothing to do with each other can't share one.
    let other = "class Other<A> { less as <=: A -> A -> Sort }\n";
    for (bounds, why) in [
        ("Low + Other", "`<=` would have two meanings on `K`, one from `Other`, and one from `Pre`, which `Low` needs. A class that extends both has one"),
        ("Other + Pre", "one from `Other`, and one from `Pre`. A class"),
        ("Full + Part", "Leave out `Part`, since the other one has all of it"),
        ("Part + Full", "Leave out `Part`, since the other one has all of it"),
    ] { refuse(&format!("{orders}{other}theorem two<K: {bounds}>(x: K): x == x {{ Refl() }}"), why); }
    // Each type has its own, and a dictionary with a name is no bound.
    accept(&format!("{orders}{other}theorem own<K: Pre, J: Other>(x: K, y: J, h: x <= x, g: y <= y): x <= x {{ h }}"));
}

/// A class can need another one of its type. A class that extends both gives it
/// the one it has, so all the parts speak about one `≈`.
#[test]
fn parts_of_a_class_share_what_they_need() {
    accept(&format!("{PARTS}
        theorem both<K: Semi>(x: K): 1 * (0 + x) ≈ x {{ K.trans(K.one_mul(0 + x), K.zero_add(x)) }}
        theorem up<K: Ordered>(x, y: K, h: x < 0 + y): x < y {{ raise(h, K.zero_add(y)) }}
        theorem any<K: Order + Semi>(x, y: K, h: x < 1 * y): x < y {{ raise(h, K.one_mul(y)) }}
        theorem named<K: Setoid + Order>(x, y: K, h: x < y): x < y {{ raise(h, K.refl(y)) }}
        struct Gap<K: Order> {{ lo: K, hi: K, ok: lo < hi }}
        theorem Gap::raise<K: Order>(g: Gap<K>, z: K, e: g.hi ≈ z): g.lo < z {{ K.lt_congr(g.ok, K.refl(g.lo), e) }}
        theorem two<K: Order, L: Order>(x, y: K, u, v: L, h: x < y, e: y ≈ x): x < x {{ raise(h, e) }}"));
    refuse(&format!("{PARTS}theorem bad<K: Order>(x: K): x < x {{ K.refl(x) }}"), "type mismatch");
    refuse(&format!("{PARTS}theorem bad<K: Order>(x: K): x + x ≈ x {{ K.refl(x) }}"), "no class gives `+` a meaning");
    refuse(&format!("{PARTS}class Alone<A> extends Sum<A> {{ law: ∀ x: A, x + 0 ≈ x }}"), "no instance");
    let own = PARTS.replace("Order<A: Setoid> {", "Order<A> extends Setoid<A> {").replace("theorem raise", "// theorem raise");
    refuse(&own, "`Semi` and `Order` each bring their own `Setoid`");
}

/// `f` can stand for the function of all its arguments, also of those that
/// calls of `f` leave out.
#[test]
fn a_name_stands_for_the_function_of_all_arguments() {
    let steps = format!("{PARTS}
        class Steps<A>(R, S, T: A → A → Sort) {{ chain: ∀ x, y, z: A, R(x, y) → S(y, z) → T(x, z) }}
        theorem step<K: Order>({{ x, y, z: K }}, h: x < y, e: y ≈ z): x < z {{ raise(h, e) }}
        fn all<K: Order>(f: ∀ x, y, z: K, x < y → y ≈ z → x < z) → Nat {{ 0 }}\n");
    accept(&format!("{steps}
        instance<K: Order> Steps<K>(K.lt, K.same, K.lt) {{ chain := step }}
        inst fn named<K: Order> → Steps<K>(K.same, K.same, K.same) {{ Steps {{ chain: K.trans }} }}
        theorem given<K: Order>: ∀ x, y, z: K, x < y → y ≈ z → x < z {{ step }}
        theorem less<K: Order>(x: K): ∀ y, z: K, x < y → y ≈ z → x < z {{ step }}
        fn passed<K: Order> → Nat {{ all<K>(step) }}"));
    refuse(&format!("{steps}theorem bad<K: Order>: ∀ x, y, z: K, x < y → y ≈ z → z < x {{ step }}"), "type mismatch");
    refuse(&format!("{steps}instance<K: Order> Steps<K>(K.lt, K.same, K.same) {{ chain := step }}"), "type mismatch");
}

/// A literal gives all the fields in one list, and each part gets its own.
#[test]
fn a_literal_of_a_class_in_parts_is_flat() {
    let nats = "axiom Less(x, y: Nat): Sort; axiom less(x, y: Nat): Less(x, y);
        inst fn nats -> Ordered<Nat> { Ordered {
        same: λ x y => Nat, refl: λ x => 0, symm: λ x y h => 0, trans: λ x y z h g => 0,
        zero: 5, add: λ x y => x, zero_add: λ x => 0, one: 7, mul: λ x y => y, one_mul: λ x => 0,
        mul_add: λ x y z => 0, lt: Less, lt_congr: λ x x2 y y2 h g f => less(x2, y2), pos: less(5, 7),
    } }\n";
    accept(&format!("{PARTS}{nats}theorem at: nats.mul(4, nats.one) == 7 {{ Refl() }}
        theorem use(x, y: Nat, h: Less(x, y)): Less(x, y) {{ raise(h, nats.refl(y)) }}"));
    refuse(&format!("{PARTS}{}", nats.replace("one: 7, ", "")), "missing required field `one`");
}

/// `K.f(x)` for a function `f` of the class, not only for a field.
#[test]
fn functions_of_a_class_are_called_on_the_type() {
    let twice = "fn Ring::twice<K: Ring>(x: K) -> K { x + x }
        theorem Ring::flip<K: Ring>({ x, y: K }, h: x ≈ y): y ≈ x { K.symm(h) }\n";
    accept(&format!("{RING}{twice}
        theorem at<K: Ring>(x: K): K.twice(x) == Ring::twice(x) {{ Refl() }}
        theorem back<K: Ring>({{ x, y: K }}, h: x ≈ y): y ≈ x {{ K.flip(h) }}"));
    refuse(&format!("{RING}{twice}fn f<K: Ring>(x: K) -> K {{ K.thrice(x) }}"), "no class of `K` has `thrice`");
}

/// `1 + 1` has the type that is expected, like `1`.
#[test]
fn sums_of_numbers_take_the_expected_type() {
    let two = RING.replace("neg_add:", "one as 1: A, neg_add:");
    accept(&format!("{two}
        theorem at<K: Ring>(x: K, h: x ≈ 1 + 1): x ≈ K.add(K.one, K.one) {{ h }}
        fn Always<K: Ring>(f: Nat -> K, c: K) -> Sort {{ ∀ n: Nat, f(n) == c }}
        theorem constant<K: Ring>(c: K): Always(λ _ => c, c) {{ λ _ => Refl() }}
        theorem later<K: Ring>(x: K): Always(λ _ => K.one, K.one) {{ constant(1) }}"));
    refuse(&format!("{two}theorem at<K: Ring>(x: K, h: x ≈ 1 + 1): x ≈ 1 {{ h }}"), "type mismatch");
}

#[test]
fn an_empty_match_ends_a_contradiction() {
    accept("fn any<A>(h: Empty) -> A { match h {} }
        theorem t(P: Sort, h: Empty): P { match h {} }");
    refuse("fn f(n: Nat) -> Nat { match n {} }", "");
}

/// A declaration in a section is the one with the parameters written out.
#[test]
fn section_parameters_go_in_front_of_every_declaration() {
    accept(&format!("{RING}
        section<K: Ring>(x: K) {{
            fn twice -> K {{ x + x }}
            theorem keep({{ y: K }}, h: x ≈ y): x ≈ y {{ h }}
            namespace Deep<B>(b: B) {{ fn first<C>(c: C) -> K {{ x }} }}
        }}
        section<K: Ring>({{ d: K -> Sort }}, all: ∀ x: K, d(x)) {{ theorem at(x: K): d(x) {{ all(x) }} }}
        section<K: Ring>({{ y: K }}) {{
            theorem unused(x: K): 0 + x ≈ x {{ K.zero_add(x) }}
            theorem mentioned(h: y ≈ 0): y ≈ 0 {{ h }}
        }}
        struct Under<K: Ring>(x, y: K) {{ below: x ≈ y }}
        theorem under<K: Ring>({{ x, y: K }}, h: Under(x, y)): x ≈ y {{ h.below }}
        theorem written<K: Ring>({{ x, y: K }}, h: Under<K>(x, y)): x ≈ y {{ under(h) }}
        fn twiceOut<K: Ring>(x: K) -> K {{ x + x }}
        fn firstOut<K: Ring, B, C>(x: K, b: B, c: C) -> K {{ x }}
        theorem one<K: Ring>(x: K): twice(x) == twiceOut(x) {{ Refl() }}
        theorem two<K: Ring>(x: K): Deep::first(x, 1, 2) == firstOut(x, 1, 2) {{ Refl() }}
        theorem three<K: Ring>(d: K -> Sort, all: ∀ x: K, d(x)): d(0) {{ at(all, 0) }}"));
}

const EXISTS: &str = "inductive Exists<A>(P: A -> Sort) { mk(x: A, h: P(x)) }\n";

#[test]
fn angle_brackets_build_and_take_apart_a_single_constructor() {
    accept(&format!("{LOGIC}{EXISTS}
        fn swap(P, Q: Sort, h: P ∧ Q) -> Q ∧ P {{ let ⟨p, q⟩ := h; ⟨q, p⟩ }}
        fn turn(P, Q, R: Sort, h: P ∧ Q ∧ R) -> R ∧ P ∧ Q {{ let ⟨p, q, r⟩ := h; ⟨r, p, q⟩ }}
        fn pick(P, Q, R: Sort, h: (P ∧ Q) ∧ R) -> Q {{ match h {{ ⟨⟨_, q⟩, _⟩ => q }} }}
        fn some(P, Q: Nat -> Sort, h: ∃ n: Nat, P(n) ∧ Q(n)) -> ∃ n: Nat, Q(n) ∧ P(n) {{ let ⟨n, p, q⟩ := h; ⟨n, q, p⟩ }}
        fn two(P: Nat -> Nat -> Sort, h: ∀ x, y: Nat, P(x, y)) -> ∃ x, y: Nat, P(x, y) {{ ⟨0, 1, h(0, 1)⟩ }}"));
    refuse(&format!("{LOGIC}fn f(P, Q: Sort, h: P ∨ Q) -> P {{ let ⟨p, q⟩ := h; p }}"), "a type with one constructor apart");
    refuse(&format!("{LOGIC}fn f(P, Q: Sort, p: P) -> P ∨ Q {{ ⟨p, p⟩ }}"), "builds a type with one constructor");
    refuse(&format!("{LOGIC}fn f(P, Q: Sort, p: P) -> P ∧ Q {{ ⟨p⟩ }}"), "wrong number of values");
    refuse(&format!("{LOGIC}fn f(P, Q: Sort, h: P ∧ Q) -> P {{ let ⟨p, q, r⟩ := h; p }}"), "one constructor");
}

#[test]
fn iff_is_a_pair_of_implications() {
    accept("fn Same(a: Nat) -> Sort { a == 1 ↔ 1 == a }
        fn there(a: Nat, h: Same(a), x: a == 1) -> 1 == a { h.fst(x) }
        fn back(a: Nat, h: Same(a), x: 1 == a) -> a == 1 { h.snd(x) }");
    refuse("fn there(a: Nat, h: a == 1 ↔ 2 == a, x: 2 == a) -> a == 1 { h.fst(x) }", "type mismatch");
}

#[test]
fn deeply_nested_type_arguments() {
    let nested = (0..40).fold("Nat".to_string(), |t, _| format!("Two<Nat, {t}>"));
    accept(&format!("inductive Two<A, B> {{ both(a: A, b: B) }} fn f(x: {nested}) -> {nested} {{ x }}"));
}

/// After `have`, its name stands for a proof of the statement and no more.
/// `let` keeps the value.
#[test]
fn have_forgets_the_value() {
    accept("theorem t: 3 == 3 { let n: Nat := 3; let h: n == 3 := Refl(); h }");
    refuse("theorem t: 3 == 3 { have n: Nat := 3; let h: n == 3 := Refl(); h }", "type mismatch");
    accept("theorem t(a, b: Nat, h: a == b): b == a { have g: a == b := h; have back: b == a := J(λ x _ => x == a, Refl(), g); back }");
    // The statement of a later one can mention an earlier one.
    accept("theorem t(P: Nat -> Type, a: Nat, h: P(a)): P(a) { have n: P(a) := h; have m: n == n := Refl(); n }");
    // Taking the value apart hides it too.
    let some = "struct Some(P: Nat -> Type) { of: Nat, proof: P(of) }
        fn one -> Some(λ n => n == 3) { ⟨3, Refl()⟩ }";
    accept(&format!("{some} theorem t: Some(λ n => n == 3) {{ have ⟨n, h⟩ := one(); ⟨n, h⟩ }}"));
    refuse(&format!("{some} theorem t: 3 == 3 {{ have ⟨n, h⟩ := one(); let k: n == 3 := Refl(); k }}"), "type mismatch");
    // Without a type to prove, the value takes the place of the name again.
    accept("fn f(a: Nat) -> Nat { have n: Nat := a; let m := { have k: Nat := n; k }; m }
        theorem t(a: Nat): f(a) == a { Refl() }");
}

/// What the tests below calculate with: a class whose sums and products are its
/// own, and propositions about functions that have a name.
const CALC: &str = "class Calc<A> {
        same as ≈: A -> A -> Sort, refl: ∀ x: A, x ≈ x,
        neg as -: A -> A, add as +: A -> A -> A, mul as *: A -> A -> A,
        add_congr: ∀ { x, x2, y, y2: A }, x ≈ x2 -> y ≈ y2 -> x + y ≈ x2 + y2,
        neg_congr: ∀ { x, x2: A }, x ≈ x2 -> -x ≈ -x2,
    }
    fn Agree<K: Calc>(f, g: K -> K) -> Sort { ∀ x: K, f(x) ≈ g(x) }
    theorem Agree::add<K: Calc>({ f, g, p, q: K -> K }, hf: Agree(f, p), hg: Agree(g, q)): Agree(f + g, p + q) { λ x => K.add_congr(hf(x), hg(x)) }
    theorem Agree::neg<K: Calc>({ f, p: K -> K }, hf: Agree(f, p)): Agree(-f, -p) { λ x => K.neg_congr(hf(x)) }
    theorem Agree::left<K: Calc>({ f, p: K -> K }, c: K, hf: Agree(f, p)): Agree(c + f, c + p) { λ x => K.add_congr(K.refl(c), hf(x)) }
    theorem Agree::all<K: Calc>(f: K -> K): Agree(f, f) { λ x => K.refl(f(x)) }\n";

/// `hf.add(hg)` is `Agree::add(hf, hg)`, where `Agree` stands for a `∀`.
#[test]
fn a_named_proposition_has_methods() {
    let on = |statement: &str, proof: &str| format!("{CALC}theorem t<K: Calc>(c: K, f, g, p, q: K -> K, hf: Agree(f, p), hg: Agree(g, q)): {statement} {{ {proof} }}");
    accept(&on("Agree(f + -g, p + -q)", "hf.add(hg.neg)"));
    accept(&on("Agree(-(f + g), -(p + q))", "hf.add(hg).neg()"));
    // The value before the dot fills the first parameter that is about `Agree`.
    accept(&on("Agree(c + f, c + p)", "hf.left(c)"));
    // It still is what the name stands for.
    accept(&on("f(c) ≈ p(c)", "hf(c)"));
    refuse(&on("Agree(f, p)", "hf.foo(hg)"), "`Agree(f, p)` has no `foo`, and there is no `Agree::foo`");
    refuse(&on("Agree(f, p)", "hf.all(f)"), "`Agree::all` takes no `Agree`, so it can't follow a dot. Write `Agree::all(…)`");
    refuse(&on("f(c) ≈ p(c)", "hf(c).refl()"), "It is a law of the class: `K.refl(hf(c))`");
}

/// `f * g` is the function that multiplies the values, and no other term.
#[test]
fn operators_work_on_functions() {
    let on = |statement: &str| format!("{CALC}theorem t<K: Calc>(c: K, d: K -> Nat, f, g: K -> K, u, v: Nat -> K -> K): {statement} {{ Refl() }}");
    for same in [
        "f * g + -f == λ x => f(x) * g(x) + -f(x)",
        "c * f + c == λ x => c * f(x) + c",
        "u * v == λ n x => u(n, x) * v(n, x)",
        "f ∘ g == λ x => f(g(x))",
        "(f * λ x => x) == λ x => f(x) * x",
    ] { accept(&on(same)) }
    refuse(&on("u * f == u"), "type mismatch");
    refuse(&on("(f + d) == f"), "type mismatch");
    // A relation between functions has no meaning yet.
    refuse(&on("f ≈ g"), "no class gives `≈` a meaning for `K -> K`");
}
