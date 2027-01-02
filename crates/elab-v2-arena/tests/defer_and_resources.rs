#![forbid(unsafe_code)]
use heather_elab_v2_arena::{Error, Module, ResourceParamMode, ResourceReturnMode};
use heather_syntax_v2::parse_file;

fn elaborate(src: &str) -> Result<Module, Error> {
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "parse errors: {:?}", ast.errors);
    let mut m = Module::default();
    m.extend_with(&ast, drop)?;
    Ok(m)
}

fn good(src: &str) -> Module {
    elaborate(src).unwrap_or_else(|e| panic!("{} at {:?}", e.message, &src[e.span]))
}

fn bad(src: &str) -> Error {
    elaborate(src).err().expect("unexpected success")
}

#[test]
fn defer_runs_in_lifo_order_after_tail_and_updates_lent_state() {
    good(r#"
        struct Pair<A, B> { fst: A, snd: B }
        fn Pair::Named(names: Nat, T: Sort) -> Sort { T }
        inductive Log { Nil, Push(v: Nat, rest: Log) }

        fn record(log: &mut Log, v: Nat) -> Unit {
            log = Log::Push(v, log);
        }

        fn snapshot(log: &mut Log) -> Log {
            defer record(&mut log, 1);
            defer record(&mut log, 2);
            record(&mut log, 3);
            log
        }

        // Tail returns the pre-defer log (`[3]`), while the `&mut` output receives
        // defers in LIFO order (`[1, 2, 3]`).
        theorem tail_is_pre_defer: (snapshot(Log::Nil)).fst == Log::Push(3, Log::Nil) { Refl() }
        theorem lent_is_post_defer:
            (snapshot(Log::Nil)).snd == Log::Push(1, Log::Push(2, Log::Push(3, Log::Nil)))
        { Refl() }
    "#);
}

#[test]
fn defer_in_nested_blocks_and_branches_scopes_cleanly() {
    good(r#"
        inductive Bool { True, False }
        struct Pair<A, B> { fst: A, snd: B }
        fn Pair::Named(names: Nat, T: Sort) -> Sort { T }
        inductive Log { Nil, Push(v: Nat, rest: Log) }

        fn record(log: &mut Log, v: Nat) -> Unit {
            log = Log::Push(v, log);
        }

        fn scoped(log: &mut Log, b: Bool) -> Unit {
            defer record(&mut log, 10);
            {
                defer record(&mut log, 20);
                record(&mut log, 1);
            };
            if b {
                defer record(&mut log, 30);
                record(&mut log, 2);
            } else {
                record(&mut log, 3);
            };
            record(&mut log, 4);
        }

        // Expected order for True: 1 -> 20 -> 2 -> 30 -> 4 -> 10.
        theorem scoped_true:
            scoped(Log::Nil, Bool::True)
            == Log::Push(10, Log::Push(4, Log::Push(30, Log::Push(2, Log::Push(20, Log::Push(1, Log::Nil))))))
        { Refl() }

        // Expected order for False: 1 -> 20 -> 3 -> 4 -> 10.
        theorem scoped_false:
            scoped(Log::Nil, Bool::False)
            == Log::Push(10, Log::Push(4, Log::Push(3, Log::Push(20, Log::Push(1, Log::Nil)))))
        { Refl() }
    "#);
}

#[test]
fn defer_block_and_explicit_discard_and_unit_destructor() {
    good(r#"
        struct Pair<A, B> { fst: A, snd: B }
        fn Pair::Named(names: Nat, T: Sort) -> Sort { T }
        linear struct Handle { fd: Nat }

        fn bump_ret(n: &mut Nat) -> Nat {
            let old = n;
            n = Succ(n);
            old
        }

        fn drop_handle(h: Handle) -> Unit { () }
        register resource_primitive drop_handle;

        fn use_all(n: &mut Nat) -> Nat {
            let h = Handle::mk(7);
            defer drop_handle(h);
            defer {
                let _ = bump_ret(&mut n);
                let _ = bump_ret(&mut n);
            }
            n
        }

        theorem tail_before_defer: (use_all(5)).fst == 5 { Refl() }
        theorem two_bumps_in_defer: (use_all(5)).snd == 7 { Refl() }
    "#);
}

#[test]
fn defer_refuses_discarded_non_unit_results_and_early_exits() {
    let base = r#"
        struct Pair<A, B> { fst: A, snd: B }
        fn Pair::Named(names: Nat, T: Sort) -> Sort { T }
        fn fallible(n: &mut Nat) -> Nat { let old = n; n = Succ(n); old }
        fn plain(n: Nat) -> Nat { n }
    "#;

    let e1 = bad(&format!("{base} fn bad1(n: &mut Nat) -> Unit {{ defer fallible(&mut n); }}"));
    assert!(e1.message.contains("also gives an answer"), "{e1:?}");

    let e2 = bad(&format!("{base} fn bad2(n: &mut Nat) -> Unit {{ defer plain(n); }}"));
    assert!(e2.message.contains("changes nothing that is lent to it"), "{e2:?}");

    let e3 = bad(&format!("{base} fn bad3(n: &mut Nat) -> Unit {{ defer {{ return; }} }}"));
    assert!(e3.message.contains("`return` is not allowed inside `defer`"), "{e3:?}");

    let e4 = bad(&format!("{base} fn bad4(n: &mut Nat) -> Unit {{ defer {{ break; }} }}"));
    assert!(e4.message.contains("`break` is not allowed inside `defer`"), "{e4:?}");

    let e5 = bad(&format!("{base} fn bad5(n: &mut Nat) -> Unit {{ defer {{ continue; }} }}"));
    assert!(e5.message.contains("`continue` is not allowed inside `defer`"), "{e5:?}");
}

#[test]
fn linear_structural_propagation_and_prop_exemption() {
    let m = good(r#"
        linear struct File { fd: Nat }
        linear inductive Token { Live(n: Nat) }
        struct Plain { x: Nat }
        struct HoldsFile { f: File, n: Nat }
        inductive Maybe<A> { Nothing, Just(v: A) }
        inductive Either<A, B> { Left(a: A), Right(b: B) }
        inductive Chain<A> { Empty, More(head: A, tail: Chain<A>) }
        prop struct Fact { f: File }
        struct WithProp { n: Nat, prop proof: Fact }
        fn FileAlias -> Sort { File }

        fn probe_file(x: File) -> File { x }
        fn probe_token(x: Token) -> Token { x }
        fn probe_plain(x: Plain) -> Nat { 0 }
        fn probe_holds(x: HoldsFile) -> HoldsFile { x }
        fn probe_maybe_file(x: Maybe<File>) -> Maybe<File> { x }
        fn probe_maybe_nat(x: Maybe<Nat>) -> Nat { 0 }
        fn probe_either_file(x: Either<Nat, File>) -> Either<Nat, File> { x }
        fn probe_chain_file(x: Chain<File>) -> Chain<File> { x }
        fn probe_chain_nat(x: Chain<Nat>) -> Nat { 0 }
        fn probe_fact(x: Fact) -> Nat { 0 }
        fn probe_with_prop(x: WithProp) -> Nat { 0 }
        fn probe_alias(x: FileAlias) -> FileAlias { x }
    "#);

    assert!(m.is_linear_family(m.decl_id("File").unwrap()));
    assert!(m.is_linear_family(m.decl_id("Token").unwrap()));
    assert!(!m.is_linear_family(m.decl_id("Plain").unwrap()));
    assert!(!m.is_linear_family(m.decl_id("HoldsFile").unwrap()));

    let first_param_linear = |fn_name: &str| {
        let id = m.decl_id(fn_name).unwrap();
        let dom = {
            let db = m.arena();
            let ty = db.decl_type(id).unwrap();
            db.view(ty).unwrap().children().next().unwrap()
        };
        m.has_linear_type(dom)
    };

    assert!(first_param_linear("probe_file"));
    assert!(first_param_linear("probe_token"));
    assert!(!first_param_linear("probe_plain"));
    assert!(first_param_linear("probe_holds"));
    assert!(first_param_linear("probe_maybe_file"));
    assert!(!first_param_linear("probe_maybe_nat"));
    assert!(first_param_linear("probe_either_file"));
    assert!(first_param_linear("probe_chain_file"));
    assert!(!first_param_linear("probe_chain_nat"));
    assert!(!first_param_linear("probe_fact"));
    assert!(!first_param_linear("probe_with_prop"));
    assert!(first_param_linear("probe_alias"));
}

#[test]
fn option_b_resource_signatures_validate_and_record_metadata() {
    let m = good(r#"
        struct Pair<A, B> { fst: A, snd: B }
        fn Pair::Named(names: Nat, T: Sort) -> Sort { T }
        struct Disk { tag: Nat }
        linear struct File { fd: Nat }
        linear struct PinGuard { addr: Nat }

        fn open(d: &mut steady Disk) -> split(d) File { File::mk(d.tag) }
        register resource_primitive open;
        fn close(d: &mut Disk, f: merge(d) File) -> Unit { d = Disk::mk(f.fd); }
        register resource_primitive close;
        fn pin_disk(d: &mut Disk) -> pin(d) PinGuard { PinGuard::mk(d.tag) }
        register resource_primitive pin_disk;
        fn unpin_disk(d: &mut Disk, g: unpin PinGuard) -> Unit { d = Disk::mk(g.addr); }
        register resource_primitive unpin_disk;
        fn id_file(f: forward File) -> forward(f) File { f }
        fn generic_close<F>(d: &mut Disk, f: merge(d) F) -> Unit { }
        register resource_primitive generic_close;
        extern C fn c_open(d: Disk) -> split(d) File;
    "#);

    let open = m.resource_sig(m.decl_id("open").unwrap()).unwrap();
    assert_eq!(open.params, vec![Some(ResourceParamMode::Steady)]);
    assert_eq!(open.ret, Some(ResourceReturnMode::Split("d".into())));

    let close = m.resource_sig(m.decl_id("close").unwrap()).unwrap();
    assert_eq!(close.params, vec![None, Some(ResourceParamMode::Merge("d".into()))]);
    assert_eq!(close.ret, None);

    let pin_disk = m.resource_sig(m.decl_id("pin_disk").unwrap()).unwrap();
    assert_eq!(pin_disk.ret, Some(ResourceReturnMode::Pin("d".into())));

    let unpin_disk = m.resource_sig(m.decl_id("unpin_disk").unwrap()).unwrap();
    assert_eq!(unpin_disk.params, vec![None, Some(ResourceParamMode::Unpin)]);

    let id_file = m.resource_sig(m.decl_id("id_file").unwrap()).unwrap();
    assert_eq!(id_file.params, vec![Some(ResourceParamMode::Forward)]);
    assert_eq!(id_file.ret, Some(ResourceReturnMode::Forward("f".into())));

    let c_open = m.resource_sig(m.decl_id("c_open").unwrap()).unwrap();
    assert_eq!(c_open.params, vec![None]);
    assert_eq!(c_open.ret, Some(ResourceReturnMode::Split("d".into())));
}

#[test]
fn option_b_resource_signatures_reject_invalid_annotations() {
    let base = r#"
        struct Pair<A, B> { fst: A, snd: B }
        fn Pair::Named(names: Nat, T: Sort) -> Sort { T }
        struct Disk { tag: Nat }
        linear struct File { fd: Nat }
    "#;

    let cases = [
        ("fn f(d: &mut Disk, x: merge(nope) File) -> Unit { }", "which is not a parameter"),
        ("fn f(x: merge(x) File) -> Unit { }", "cannot merge a parameter into itself"),
        ("fn f(d: &mut Disk) -> split(nope) File { File::mk(0) }", "which is not a parameter"),
        ("fn f(d: &mut Disk) -> pin(nope) File { File::mk(0) }", "which is not a parameter"),
        ("fn f(x: File) -> forward(x) File { x }", "requires parameter `x` to be marked `forward`"),
        ("fn f(d: &mut Disk, n: merge(d) Nat) -> Unit { }", "expects a linear parameter type"),
        ("fn f(n: unpin Nat) -> Unit { }", "expects a linear pin-guard parameter type"),
        ("fn f(n: forward Nat) -> forward(n) Nat { n }", "expects a linear parameter type"),
        ("fn f(d: &mut Disk) -> split(d) Nat { 0 }", "expects a linear return type"),
        ("fn f(d: &mut Disk) -> split(d) Unit { }", "expects a linear return type"),
        ("fn f(d: &mut Disk) -> pin(d) Nat { 0 }", "expects a linear return type"),
    ];

    for (decl, msg) in cases {
        let e = bad(&format!("{base}\n{decl}"));
        assert!(e.message.contains(msg), "for `{decl}` expected `{msg}`, got: {e:?}");
    }
}
