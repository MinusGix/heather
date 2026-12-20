use heather_elab_v2::elaborate;
use heather_syntax_v2::parse_file;

fn good(src: &str) {
    elaborate(src).unwrap_or_else(|e| panic!("{} at {:?}",e.message,&src[e.span.start as usize..e.span.end as usize]));
}

#[test]
fn reassign_reads_previous_version() {
    good(r#"
        fn bump(n: Nat) -> Nat {
            var x: Nat := n;
            x = Succ(x);
            let snapshot = x;
            x = 0;
            x = Succ(snapshot);
            x
        }
        theorem bumped: bump(3) == 5 = Refl();
    "#);
}

#[test]
fn branches_join_and_respect_shadowing() {
    good(r#"
        inductive Bool { True, False }
        fn choose(b: Bool) -> Nat {
            var x := 1;
            var y := 2;
            if b { x = y; y = Succ(x); } else { y = x; var x := 8; x = 9; };
            if b { x = y; } else { y = 6; };
            x
        }
        theorem yes: choose(True) == 3 = Refl();
        theorem no: choose(False) == 1 = Refl();
    "#);
    let src = "inductive Bool { False, True } fn bad -> Nat {
        var x := 0; if True { x = 1; } else { x = False; }; x }";
    let e = elaborate(src).unwrap_err();
    assert_eq!(&src[e.span.start as usize..e.span.end as usize],"False");
}

#[test]
fn nat_indices_and_nested_state() {
    good(r#"
        inductive Bool { False, True }
        theorem arithmetic: 1 + 2 <= 3 = by omega;
        fn sum(n: Nat, b: Bool) -> Nat {
            var acc := 0;
            var count := 0;
            for n |i| {
                if b { acc = acc + i; } else { acc = count; };
                count = Succ(count);
            }
            acc + count
        }
        theorem empty: sum(0, True) == 0 = Refl();
        theorem total: sum(4, True) == 10 = Refl();
        theorem other: sum(4, False) == 7 = Refl();
    "#);
}

#[test]
fn list_fold_is_left_to_right() {
    good(r#"
        inductive List.[u](implicit A: Sort(u)): Sort(u) { Nil, Cons(x: A, xs: List(A)) }
        theorem arithmetic: 1 + 2 <= 3 = by omega;
        fn digits(xs: List(Nat)) -> Nat {
            var acc := 0;
            for xs |x| { acc = acc + acc + x; }
            acc
        }
        theorem empty: digits(Nil) == 0 = Refl();
        theorem ordered: digits(Cons(2, Cons(3, Nil))) == 7 = Refl();
    "#);
}

#[test]
fn unbounded_while_rolls_back_the_declaration() {
    let mut m = elaborate("fn keep -> Nat { 1 }").unwrap();
    let before = m.env().len();
    let statement = "while x { x = Succ(x); }";
    let src = format!("fn bad -> Nat {{ var x := 0; {statement} x }}");
    let e = m.extend(&parse_file(&src)).unwrap_err();
    assert_eq!(&src[e.span.start as usize..e.span.end as usize],statement);
    assert_eq!(e.message,"K1 requires a bound, fuel or decreasing measure for while. Use for over Nat or List.");
    assert_eq!(m.env().len(),before);
    assert!(m.lookup("bad").is_none());
    m.extend(&parse_file("fn bad -> Nat { keep }")).unwrap();
}

#[test]
fn mut_parameters_are_local_values() {
    good(r#"
        fn advance(mut x: Nat, n: Nat) -> Nat {
            x = Succ(x);
            for n |i| { x = Succ(x); }
            x
        }
        fn caller -> Nat {
            var original := 3;
            let result = advance(original, 2);
            original
        }
        theorem changed: advance(3, 2) == 6 = Refl();
        theorem unchanged: caller == 3 = Refl();
    "#);
}

#[test]
fn immutable_targets_and_unsupported_mut_are_located() {
    for (src,msg) in [
        ("fn bad -> Nat { let x = 1; x = 2; x }","local var"),
        ("fn bad -> Nat { var x := 1; let x = 2; x = 3; x }","local var"),
        ("axiom bad(mut x: Nat): Nat;","only supported on fn"),
    ] {
        let e = elaborate(src).unwrap_err();
        assert!(e.message.contains(msg),"{e:?}");
        assert_eq!(&src[e.span.start as usize..e.span.end as usize],"x");
    }
}

#[test]
fn nested_loops_keep_local_state_and_hide_captures() {
    good(r#"
        fn nested -> Nat {
            var i := 4;
            var total := 0;
            for 3 |i| {
                var local := total;
                for i |j| { local = Succ(local); }
                total = local;
            }
            for total |k| { i = Succ(i); }
            i
        }
        theorem result: nested == 7 = Refl();
    "#);
}

#[test]
fn rejects_non_lists_and_malformed_list_shapes() {
    for decl in [
        "inductive Other { Nil, Cons(x: Nat, tail: Other) }",
        "inductive List { Nil, Cons(x: Nat, tail: Nat) }",
    ] {
        let src = format!("{decl} fn bad -> Nat {{ var x := 0; for Nil |i| {{ x = i; }} x }}");
        let e = elaborate(&src).unwrap_err();
        assert!(e.message.contains("expected List"),"{e:?}");
        assert_eq!(&src[e.span.start as usize..e.span.end as usize],"Nil");
    }
}

#[test]
fn optional_update_threads_struct_and_counter() {
    good(r#"
        inductive Option<A> { Some(x: A), None }
        struct Point { x: Nat, y: Nat }
        fn update(mut p: Point, value: Option<Nat>, mut count: Nat) -> Point {
            for value |x| {
                let old = p.x;
                let bound: x < Succ(x) := by omega;
                count = Succ(count);
                p = MkPoint(old + x, count);
            }
            p
        }
        theorem skip: update(MkPoint(2, 3), None, 4) == MkPoint(2, 3) = Refl();
        theorem once: update(MkPoint(2, 3), Some(7), 4) == MkPoint(9, 5) = Refl();
    "#);
}

#[test]
fn option_iteration_checks_shape_and_local_proofs() {
    good(r#"
        inductive Option<A> { None, Some(x: A) }
        fn pick(o: Option<Nat>, a,b: Nat, h: a == b) -> Nat {
            var result := a;
            var backup := b;
            for o |n| {
                let same: a == b := by rw(h);
                backup = n;
                result = Succ(backup);
            }
            result
        }
        theorem chosen: pick(Some(3), 1, 1, Refl()) == 4 = Refl();
    "#);
    let src = "inductive Option { None, Some(x: Nat, y: Nat) }
        fn bad -> Nat { var x := 0; for None |n| { x = n; } x }";
    let e = elaborate(src).unwrap_err();
    assert_eq!(&src[e.span],"None");
    assert!(e.message.contains("expected Option"));
}
