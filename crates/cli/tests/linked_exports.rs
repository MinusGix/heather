//! `crates/linked/generated/exports.rs` is what its generator writes.
//!
//! The file is the linked crate's one `unsafe` module: the `global_asm!` of
//! every export, a `safe fn` for each function of words, and for each
//! function over a span a safe wrapper over `&[u8]`, or `&mut [u8]` where
//! the code stores, whose `SAFETY` comment is the certificate's premises
//! (docs/native/native-library-exports-design.md §6, §7). It is written by
//! `heather_cli::linked::exports_rs` from `EXPORTS.tsv` and the signature
//! each assembly file states, which `compile-x86` writes from the values
//! its certificate is stated with. This holds the file on disk to that, so
//! a hand edit to a declaration or a `SAFETY` comment fails here; that the
//! assembly is the compiler's is `native_linked.rs`. No compiler runs, so
//! this is in every lane. A difference is fixed by `scripts/linked`.
#[test]
fn the_declarations_are_generated() {
    let generated = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../linked/generated");
    let read = |name: &str| std::fs::read_to_string(generated.join(name)).map_err(|e| format!("crates/linked/generated/{name}: {e}"));
    let manifest = read("EXPORTS.tsv").unwrap();
    let text = heather_cli::linked::exports_rs(&manifest, &|function| read(&format!("{function}.s"))).unwrap_or_else(|why| panic!("{why}"));
    assert!(read("exports.rs").unwrap() == text,
        "crates/linked/generated/exports.rs is not what `heather linked-exports` writes: run scripts/linked\nexpected:\n{text}");
}

// `crates/linked/generated/owned.rs` is what its generator writes from
// `OWNED.tsv` and the signature and stack line each `compile-owned --asm`
// file states: the `owned fn` exports' declarations and safe wrappers, the
// second module the linked crate lifts `unsafe_code = "deny"` for. A hand
// edit to a wrapper or its `SAFETY` comment fails here.
#[test]
fn the_owned_declarations_are_generated() {
    let generated = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../linked/generated");
    let read = |name: &str| std::fs::read_to_string(generated.join(name)).map_err(|e| format!("crates/linked/generated/{name}: {e}"));
    let text = heather_cli::linked::owned_rs(&read("OWNED.tsv").unwrap(), &read("EXPORTS.tsv").unwrap(), &|symbol| read(&format!("{symbol}.s")))
        .unwrap_or_else(|why| panic!("{why}"));
    assert!(read("owned.rs").unwrap() == text,
        "crates/linked/generated/owned.rs is not what `heather linked-exports` writes: run scripts/linked\nexpected:\n{text}");
}

// `crates/linked/generated/constants.rs` is what its generator writes from
// `CONSTANTS.tsv` and the `def` each row names, read from the module's
// source as it is now: a `def` changed without `scripts/linked` fails
// here, so the Rust that reads the linked code's answers (the token word's
// `TOKEN_END_BITS`) holds no value of its own.
#[test]
fn the_constants_are_generated() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let generated = root.join("crates/linked/generated");
    let read = |path: &std::path::Path| std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()));
    let table = read(&generated.join("CONSTANTS.tsv")).unwrap();
    let text = heather_cli::linked::constants_rs(&table, &|module| read(&root.join(module))).unwrap_or_else(|why| panic!("{why}"));
    assert!(read(&generated.join("constants.rs")).unwrap() == text,
        "crates/linked/generated/constants.rs is not what `heather linked-exports` writes: run scripts/linked\nexpected:\n{text}");
}

// `crates/linked/generated/kinds.rs`, the token kinds both Rust crates
// number tokens by (`heather_linked::scanner::Kind`,
// `heather_syntax::lexer::ScanKind`), is what its generator writes from
// `TOKEN_KINDS` of `lib/lang/lexer/lexer_kinds.hthr`: a row or a `KIND_*`
// changed without `scripts/linked` fails here.
#[test]
fn the_token_kinds_are_generated() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let read = |path: &std::path::Path| std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()));
    let text = heather_cli::linked::kinds_rs(&|module| read(&root.join(module))).unwrap_or_else(|why| panic!("{why}"));
    assert!(read(&root.join("crates/linked/generated/kinds.rs")).unwrap() == text,
        "crates/linked/generated/kinds.rs is not what `heather linked-exports` writes: run scripts/linked\nexpected:\n{text}");
}

// The table's parameters are held to the code's own signature: a row that
// names a span where the checked-in code takes a word is refused, on the
// real files, and so is one that lends a span the other way: to read where
// the code stores (a `&[u8]` the code would write through), or to write
// where it only reads.
#[test]
fn a_row_the_code_does_not_take_is_refused() {
    let generated = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../linked/generated");
    let read = |name: &str| std::fs::read_to_string(generated.join(name)).map_err(|e| format!("crates/linked/generated/{name}: {e}"));
    let rows = heather_cli::linked::exports(&read("EXPORTS.tsv").unwrap()).unwrap();
    use heather_cli::linked::Kind;
    let spans: Vec<_> = rows.iter().filter(|row| row.parameters.iter().any(|(_, kind)| *kind != Kind::Word)).collect();
    for kind in [Kind::Span, Kind::SpanMut] {
        assert!(spans.iter().any(|row| row.parameters.iter().any(|(_, k)| *k == kind)), "no export takes a {kind:?}");
    }
    for row in spans {
        // The span declared as two words, as a hand-written declaration of
        // the same arity would have it.
        let words: Vec<String> = row.parameters.iter().flat_map(|(name, kind)| match kind {
            Kind::Span | Kind::SpanMut => vec![name.clone(), format!("{name}_length")],
            Kind::Word => vec![name.clone()],
        }).collect();
        // And each span lent the other way.
        let turned: Vec<String> = row.parameters.iter().map(|(name, kind)| match kind {
            Kind::Span => format!("{name}: span mut"),
            Kind::SpanMut => format!("{name}: span"),
            Kind::Word => name.clone(),
        }).collect();
        for parameters in [words, turned] {
            let manifest = format!("{}\t{} = {}\t{}\n", row.module, row.symbol, row.function, parameters.join(", "));
            let refused = heather_cli::linked::exports_rs(&manifest, &|function| read(&format!("{function}.s"))).unwrap_err();
            assert!(refused.contains("its compiled code takes"), "{refused}");
        }
    }
}

// Coverage only. The library suite checks the actual equalities. Require a
// positive client theorem that spells out the world and the source call,
// so changing both generated encoders in lockstep cannot hide a missing test.
fn source_client(decl: &mut heather_syntax::Decl) -> Option<String> {
    use heather_syntax::{DeclKind, Expr, ExprKind, TyKind};
    fn called(e: &Expr) -> Option<&str> {
        let ExprKind::App { head, .. } = &e.kind else { return None };
        let ExprKind::Var(name) = &head.kind else { return None };
        Some(name)
    }
    fn visits(e: &mut Expr, test: &impl Fn(&Expr) -> bool) -> bool {
        let mut hit = test(e);
        heather_syntax::expr_children_mut(e, &mut |child| hit = hit || visits(child, test));
        hit
    }
    if decl.kind != DeclKind::Theorem || decl.params.is_empty() { return None; }
    let function = called(&decl.body.result)?.strip_suffix("::pin")?;
    let TyKind::Eq(left, right) = &mut decl.result.kind else { return None };
    if called(left) != Some("leaf_world") || !visits(right, &|e| called(e) == Some(function)) { return None; }
    let encoder = |e: &Expr| matches!(&e.kind, ExprKind::Var(n) if n.ends_with("::pin_args") || n.ends_with("::pin_result"));
    if visits(left, &encoder) || visits(right, &encoder) { return None; }
    Some(function.to_owned())
}

fn source_clients(name: &str, src: &str) -> Vec<String> {
    let file = heather_syntax::parse_file(src).unwrap_or_else(|e| panic!("{name}: {e:?}"));
    let mut last = 0;
    file.items.into_iter().filter_map(|item| {
        let span = item.span();
        let negative = heather_cli::expect::count(&src[last..span.start]) != 0;
        last = span.end;
        if negative { return None; }
        let heather_syntax::Item::Decl(mut decl) = item else { return None };
        source_client(&mut decl)
    }).collect()
}

#[test]
fn source_coverage_requires_an_independent_positive_statement() {
    let sample = r#"
        theorem args(x: Nat): leaf_world(f::pin_args(x)) = f(x) { f::pin(x) }
        theorem result(x: Nat): leaf_world(x) = pair(f(x), f::pin_result(x)) { f::pin(x) }
        theorem other(x: Nat): leaf_world(x) = g(x) { f::pin(x) } // f(x)
        // expect-error: rejected
        theorem refused(x: Nat): leaf_world(x) = f(x) { f::pin(x) }
        theorem direct(x: Nat): leaf_world(x) = pair(g(x), x) { g::pin(x) }
    "#;
    assert_eq!(source_clients("sample", sample), ["g"]);
}

#[test]
fn linked_source_clients() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let generated = root.join("crates/linked/generated");
    let read = |name: &str| std::fs::read_to_string(generated.join(name)).unwrap();
    let owned = heather_cli::linked::owned_exports(&read("OWNED.tsv"), &read("EXPORTS.tsv")).unwrap();
    let mut missing: std::collections::BTreeSet<_> = owned.into_iter().map(|r| r.function).collect();
    for entry in std::fs::read_dir(root.join("lib/_tests/lang/ownership")).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap().to_str().unwrap();
        if !name.starts_with("owned_pin_") || !name.ends_with("_tests.hthr") { continue; }
        let src = std::fs::read_to_string(&path).unwrap();
        for f in source_clients(name, &src) { missing.remove(&f); }
    }
    assert!(missing.is_empty(), "missing independent source equations in owned_pin_*_tests.hthr for {missing:?}");
}
