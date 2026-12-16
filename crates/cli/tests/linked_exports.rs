//! `exports.rs` and `owned.rs` are the linked crate's two unsafe modules.
//! Check the Rust declarations, wrappers and safety comments against the
//! tables and assembly headers. `native_linked.rs` checks the assembly
//! against the compiler. Regenerate these files with `scripts/linked`.
//!
//! Require a separate typed source client for every linked owned function.
//! The library gate verifies the statements in Heather.

use heather_syntax::{Decl, DeclKind, Expr, ExprKind, TyKind};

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

// The kernel checks the encoder equalities, admissibility and source
// equation. Check coverage here. Each client must state both lists
// independently, with the actual parameters in source order.
fn variable(e: &Expr) -> Option<&str> {
    match &e.kind { ExprKind::Var(name) => Some(name), _ => None }
}

fn call(e: &Expr) -> Option<(&str, &[Expr])> {
    let ExprKind::App { head, args, named, .. } = &e.kind else { return None };
    if !named.is_empty() { return None; }
    let head = match &head.kind { ExprKind::TyApp { head, .. } => head, _ => head };
    Some((variable(head)?, args))
}

fn all_nodes(e: &mut Expr, test: &mut impl FnMut(&Expr) -> bool) -> bool {
    let mut ok = test(e);
    heather_syntax::expr_children_mut(e, &mut |child| ok = ok && all_nodes(child, test));
    ok
}

fn named_args(args: &[Expr], names: &[&str]) -> bool {
    args.len() == names.len() && args.iter().zip(names).all(|(e, &name)| variable(e) == Some(name))
}

// The source may take a cursor or a packed pair assembled from several
// scalar binders. Do not count a computed argument or ignore a constant.
fn source_arguments(args: &[Expr], names: &[&str]) -> bool {
    let mut fields = Vec::new();
    for e in args {
        if let Some(name) = variable(e) { fields.push(name); }
        else if let Some((ctor, args)) = call(e)
            && ctor.chars().next().is_some_and(char::is_uppercase) && !args.is_empty()
        {
            for arg in args {
                let Some(name) = variable(arg) else { return false };
                fields.push(name);
            }
        } else {
            return false;
        }
    }
    fields == names
}

// The only extra assumptions admitted by the linked clients are length
// bounds on the actual sequence inputs. A false premise, a tighter bound
// or even a bound on another field would weaken an otherwise exact proof.
type Sequence<'a> = (&'a str, Option<&'a str>);

fn sequence_path(e: &Expr) -> Option<Sequence<'_>> {
    match &e.kind {
        ExprKind::Var(name) => Some((name, None)),
        ExprKind::Dot { recv, name, tyargs, args: None, named } if tyargs.is_empty() && named.is_empty() =>
            Some((variable(recv)?, Some(name))),
        _ => None,
    }
}

fn encoded_sequence(cell: &Expr) -> Option<Sequence<'_>> {
    let value = match call(cell)? {
        ("write_result", [value]) => value,
        ("Dyn", [shape, value]) if matches!(call(shape), Some(("SNamed", [_]))) => value,
        _ => return None,
    };
    // Mapping signed bits or option encodings preserves length.
    match &value.kind {
        ExprKind::Dot { recv, name, args: Some(args), named, .. }
            if name == "map" && args.len() == 1 && named.is_empty() => sequence_path(recv),
        _ => sequence_path(value),
    }
}

fn bounded_sequence(ty: &TyKind) -> Option<Sequence<'_>> {
    let TyKind::OfExpr(e) = ty else { return None };
    let ExprKind::App { head, args, named, .. } = &e.kind else { return None };
    if !matches!(&head.kind, ExprKind::OpSymbol { symbol, .. } if symbol == "<") || !named.is_empty() { return None; }
    let [len, bound] = args.as_slice() else { return None };
    let ExprKind::Dot { recv, name, tyargs, args: Some(args), named } = &len.kind else { return None };
    if name != "len" || !tyargs.is_empty() || !args.is_empty() || !named.is_empty() { return None; }
    let ("Nat::pow", [base, width]) = call(bound)? else { return None };
    if !matches!(&base.kind, ExprKind::Num(n) if n.as_u64() == Some(2))
        || !matches!(&width.kind, ExprKind::Num(n) if n.as_u64() == Some(64))
    {
        return None;
    }
    sequence_path(recv)
}

fn source_client(decl: &mut Decl) -> Option<String> {
    if decl.kind != DeclKind::Theorem || decl.params.is_empty() { return None; }
    let TyKind::OfExpr(statement) = &mut decl.result.kind else { return None };
    let ExprKind::App { head, args, named, .. } = &mut statement.kind else { return None };
    if variable(head) != Some("PinClient") || !named.is_empty() { return None; }
    let [schema, routines, encode, result, input, actual, answer] = args.as_mut_slice() else { return None };
    let f = variable(schema)?.strip_suffix("::schema")?;
    let ("owned::program_fns", [program]) = call(routines)? else { return None };
    let program_ok = match &program.kind {
        ExprKind::CollectionLit(fs) => matches!(fs.as_slice(), [ir] if variable(ir)? == format!("{f}::ir")),
        _ => variable(program)? == format!("{f}::program"),
    };
    if !program_ok || variable(encode)? != format!("{f}::pin_args") || variable(result)? != format!("{f}::pin_result") {
        return None;
    }
    let params = decl.params.iter().map(|p| p.name.as_str()).collect::<Vec<_>>();
    let packed = |e| call(e).is_some_and(|(ctor, args)| ctor == format!("{f}_PinInput") && named_args(args, &params));
    if !packed(input) { return None; }
    let ("PinClient", [_, _, _, proof]) = call(&decl.body.result)? else { return None };
    let (pin, [witness]) = call(proof)? else { return None };
    if pin != format!("{f}::pin") || !packed(witness) { return None; }

    let independent = |e: &Expr| !variable(e).is_some_and(|s| s.ends_with("::pin_args") || s.ends_with("::pin_result"));
    // Flattening a record can repeat a parameter in adjacent columns.
    // Each column still needs an external input, in declaration order.
    let mut used = Vec::new();
    let ExprKind::CollectionLit(inputs) = &mut actual.kind else { return None };
    for cell in inputs.iter_mut() {
        let mut found = false;
        if !all_nodes(cell, &mut |e| {
            if let Some(name) = variable(e)
                && let Some(&param) = params.iter().find(|&&p| p == name)
            {
                found = true;
                if used.last() != Some(&param) { used.push(param); }
            }
            independent(e)
        }) || !found { return None; }
    }
    if used.is_empty() || !params.starts_with(&used) { return None; }
    let mut sequences = inputs.iter().filter_map(encoded_sequence).collect::<Vec<_>>();
    for premise in &decl.params[used.len()..] {
        let path = bounded_sequence(&premise.ty.kind)?;
        let index = sequences.iter().position(|&input| input == path)?;
        sequences.swap_remove(index);
    }
    if !sequences.is_empty() { return None; }

    // A let-bound source call alone says nothing about the result. Require
    // every output, including write-back, to mention that result or the
    // source call itself. The kernel checks input and output equalities.
    let direct = |e: &Expr| call(e).is_some_and(|(name, args)| name == f && source_arguments(args, &used));
    let (local, values) = match &mut answer.kind {
        ExprKind::Block(block) => {
            let [heather_syntax::Stmt::Let { name, expr, .. }] = block.stmts.as_slice() else { return None };
            if !direct(expr) { return None; }
            (Some(name.as_str()), &mut block.result.kind)
        }
        kind => (None, kind),
    };
    let ExprKind::CollectionLit(outputs) = values else { return None };
    if outputs.is_empty() { return None; }
    for cell in outputs {
        let mut found = false;
        if !all_nodes(cell, &mut |e| {
            if call(e).is_some_and(|(name, _)| name == f) {
                found = true;
                return direct(e);
            }
            if local.is_some() && variable(e) == local { found = true; }
            independent(e)
        }) || !found { return None; }
    }
    Some(f.to_owned())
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
    let original = r#"
        theorem direct(x, y, z: Nat):
            PinClient(keep::schema, owned::program_fns([keep::ir]), keep::pin_args, keep::pin_result,
                keep_PinInput(x, y, z), [word(x), word(y), word(z)], [word(keep(x, y, z))]) {
            PinClient(refl, refl, allowed, keep::pin(keep_PinInput(x, y, z)))
        }
    "#;
    assert_eq!(source_clients("sample", original), ["keep"]);
    let packed = original.replace("keep(x, y, z)", "keep(Pair(x, y), z)");
    assert_eq!(source_clients("packed", &packed), ["keep"]);
    for (before, after) in [
        ("word(y)", "word(7)"),
        ("[word(keep(x, y, z))]", "{ let r = keep(x, y, z); [word(7)] }"),
        ("[word(keep(x, y, z))]", "[word(keep(x, y, z)), word(7)]"),
        ("[word(keep(x, y, z))]", "[]"),
        ("word(y)", "word(z)"),
        ("keep(x, y, z)", "keep(x, z, z)"),
        ("keep(x, y, z)", "keep(x, z, y)"),
        ("keep(x, y, z)", "keep(x, y, 0)"),
        ("keep(x, y, z)", "other(x, y, z)"),
        ("keep_PinInput(x, y, z)", "keep_PinInput(x, z, z)"),
        ("word(x)", "keep::pin_args(x)"),
        ("word(keep(x, y, z))", "keep::pin_result(keep(x, y, z))"),
        ("keep::ir", "other::ir"),
        ("keep::pin(", "other::pin("),
        ("theorem direct", "// expect-error: rejected\ntheorem direct"),
    ] {
        let changed = original.replace(before, after);
        assert!(source_clients("mutated", &changed).is_empty(), "accepted {after}");
    }
    let weak = "theorem erased(x: Nat): leaf_world(x) = keep(x) { keep::pin(x) }";
    assert!(source_clients("old world equation", weak).is_empty());
}

#[test]
fn source_coverage_requires_bounds_on_the_encoded_sequences() {
    let original = r#"
        theorem direct(t: Table, key: Nat, room: t.data.len() < Nat::pow(2, 64)):
            PinClient(lookup::schema, owned::program_fns([lookup::ir]), lookup::pin_args, lookup::pin_result,
                lookup_PinInput(t, key, room), [write_result(t.data), read_word(key)], [word(lookup(t, key))]) {
            PinClient(refl, refl, allowed, lookup::pin(lookup_PinInput(t, key, room)))
        }
    "#;
    assert_eq!(source_clients("field", original), ["lookup"]);
    let bound = "t.data.len() < Nat::pow(2, 64)";
    let mapped = original.replace("write_result(t.data)", "Dyn(SNamed(0), t.data.map(encode))")
        .replace("room", "h").replace(bound, "t.data.len()<Nat::pow(2,64)");
    assert_eq!(source_clients("mapped", &mapped), ["lookup"]);
    for after in [
        "False", "Nat", "t.data.len() = 0", "t.data.len() < 0", "t.data.len() <= Nat::pow(2, 64)",
        "t.data.len() = Nat::pow(2, 64)", "Nat::pow(2, 64) <= t.data.len()", "t.data.take(1).len() < Nat::pow(2, 64)",
        "t.data.len() < Nat::pow(2, 63)", "t.data.len() < Nat::pow(2, 65)", "t.data.len() < Nat::pow(1, 64)",
        "t.hidden.len() < Nat::pow(2, 64)", "key.len() < Nat::pow(2, 64)", "other.len() < Nat::pow(2, 64)",
        "t.data.len() + 1 < Nat::pow(2, 64)",
    ] {
        assert!(source_clients("mutated", &original.replace(bound, after)).is_empty(), "accepted {after}");
    }
    let extra = original.replace("room: ", "extra, room: ").replace("key, room)", "key, extra, room)");
    assert!(source_clients("duplicate", &extra).is_empty());
    let missing = original.replace(&format!(", room: {bound}"), "").replace("key, room)", "key)");
    assert!(source_clients("missing", &missing).is_empty());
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
    assert!(missing.is_empty(), "missing independent PinClient proofs in owned_pin_*_tests.hthr for {missing:?}");
}
