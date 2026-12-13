//! Integration tests for Stage 1a of cross-file order independence
//! (`docs/language/package-order-independence-design.md` §9 Stage 1a):
//! cycle-tolerant loader (`loader::load_cyclic_graph`) + monotone visibility
//! fixpoint and syntactic registry head index (`heather_elab::demand_index`).

use std::path::Path;

use heather_cli::{loader, showcase};
use heather_elab::demand_index::{DemandIndex, LookupOutcome};
use heather_syntax::ast::OpFixity;

#[test]
fn stage1a_indexes_real_stdlib_closures() {
    let root = showcase::repo_root();
    let search = vec![root.join("lib/std"), root.join("lib")];
    let targets = [
        root.join("lib/std/bitvec/sint.hthr"),
        root.join("lib/std/algebra/ordered_field.hthr"),
        root.join("lib/std/parser.hthr"),
        root.join("lib/kernel_model.hthr"),
    ];
    let target_refs: Vec<&Path> = targets.iter().map(|p| p.as_path()).collect();
    let cg = loader::load_cyclic_graph(&target_refs, &search)
        .map_err(|e| e.msg)
        .expect("load_cyclic_graph on stdlib targets");

    let parsed: Vec<(String, heather_syntax::File)> = cg
        .graph
        .modules
        .iter()
        .map(|m| {
            let file = heather_syntax::parse_file(&m.src)
                .unwrap_or_else(|e| panic!("parse {}: {}", m.name, e.msg));
            (m.name.clone(), file)
        })
        .collect();
    let refs: Vec<(&str, &heather_syntax::File)> =
        parsed.iter().map(|(n, f)| (n.as_str(), f)).collect();
    let idx = DemandIndex::build(&refs, &cg.graph.imports)
        .unwrap_or_else(|e| panic!("DemandIndex::build failed: {e:?}"));

    // `sint` defines `instance(k: Nat) Cmp<SInt(k + 1)>` and `datarepr I8..I64 for SInt(...)`.
    let sint = idx.by_name["sint"];
    assert!(
        !idx.instance_candidates(sint, "Cmp", Some("SInt")).is_empty(),
        "expected Cmp<SInt(k + 1)> in sint's instance index"
    );
    assert!(
        idx.datarepr_candidates(sint, Some("SInt")).len() >= 4,
        "expected I8/I16/I32/I64 datareprs for SInt"
    );
    assert!(
        !idx.designation_candidates(sint, OpFixity::Infix, "+", Some("Nat")).is_empty(),
        "expected `+ at Nat` designation visible from sint"
    );

    // `parser` facade re-exports symbols from `parser/*` via `export self::…`.
    let parser = idx.by_name["parser"];
    assert!(
        matches!(
            idx.resolve_bare(parser, "Parser"),
            LookupOutcome::Found(e) if e.origin.origin_module == "parser/core"
        ),
        "expected `parser` facade to re-export `Parser` from `parser/core`"
    );

    // `kernel_model` facade re-exports `Tm` from `kernel_model/reduction` via `export import`.
    let km = idx.by_name["kernel_model"];
    assert!(
        matches!(
            idx.resolve_bare(km, "Tm"),
            LookupOutcome::Found(e) if e.origin.origin_module == "kernel_model/reduction"
        ),
        "expected `kernel_model` facade to re-export `Tm` from `kernel_model/reduction`"
    );

    // `common` writes `export option::{Option};` — selecting a type also
    // exposes its constructors (`Some`, `None`).
    let common = idx.by_name["common"];
    assert!(
        matches!(
            idx.resolve_bare(common, "Some"),
            LookupOutcome::Found(e) if e.origin.origin_module == "option"
        ),
        "expected `common` facade to re-export `Option`'s constructor `Some`"
    );

    // `kernel_model/reduction` contains `generate congruences(Tm);`, so unknown
    // names inside it report `NeedsGenerators` rather than premature `NotFound`.
    let km_red = idx.by_name["kernel_model/reduction"];
    assert_eq!(
        idx.resolve_bare(km_red, "some_generated_congruence"),
        LookupOutcome::NeedsGenerators(vec![km_red])
    );
}

#[test]
fn stage1a_loads_and_indexes_motivating_cyclic_stdlib_shape() {
    let dir = std::env::temp_dir().join(format!("heather-stage1a-cycle-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    // Motivating stdlib shape: nat <-> list <-> algebra, plus nat imports omega for tactics.
    std::fs::write(
        dir.join("m_nat.hthr"),
        r#"
import m_list;
import m_algebra;
import m_omega for tactics;
inductive MNat { MZero, MSucc(n: MNat) }
fn MNat::add(a: MNat, b: MNat) → MNat { a }
designation + at MNat := MNat::add
instance MCmp<MNat> { mle := λ x y => x = y }
"#,
    )
    .unwrap();
    std::fs::write(
        dir.join("m_list.hthr"),
        r#"
import m_nat;
inductive MList<A> { MNil, MCons(h: A, t: MList<A>) }
fn MList::len<A>(xs: MList<A>) → MNat { MZero }
"#,
    )
    .unwrap();
    std::fs::write(
        dir.join("m_algebra.hthr"),
        r#"
import m_nat;
class MCmp<A> { mle: A → A → Type }
"#,
    )
    .unwrap();
    std::fs::write(
        dir.join("m_omega.hthr"),
        r#"
import m_nat;
import m_list;
fn m_omega_solve() → MNat { MZero }
"#,
    )
    .unwrap();
    std::fs::write(
        dir.join("m_client.hthr"),
        "import m_nat;\nfn main() → MNat { MZero }\n",
    )
    .unwrap();

    let client_path = dir.join("m_client.hthr");
    let cg = loader::load_cyclic_graph(&[client_path.as_path()], &[dir.clone()])
        .map_err(|e| e.msg)
        .expect("load_cyclic_graph");
    assert!(cg.has_cycles());

    let parsed: Vec<(String, heather_syntax::File)> = cg
        .graph
        .modules
        .iter()
        .map(|m| (m.name.clone(), heather_syntax::parse_file(&m.src).expect("parse")))
        .collect();
    let refs: Vec<(&str, &heather_syntax::File)> =
        parsed.iter().map(|(n, f)| (n.as_str(), f)).collect();
    let idx = DemandIndex::build(&refs, &[]).expect("DemandIndex::build");

    let client = idx.by_name["m_client"];
    let nat = idx.by_name["m_nat"];
    let list = idx.by_name["m_list"];
    let algebra = idx.by_name["m_algebra"];
    let omega = idx.by_name["m_omega"];

    // `m_client` reaches `m_nat`, `m_list`, `m_algebra` in its ordinary closure,
    // but NOT `m_omega` (which `m_nat` imported `for tactics`).
    assert!(idx.modules[client].ordinary_closure.contains(&nat));
    assert!(idx.modules[client].ordinary_closure.contains(&list));
    assert!(idx.modules[client].ordinary_closure.contains(&algebra));
    assert!(!idx.modules[client].ordinary_closure.contains(&omega));
    assert!(idx.modules[nat].tactic_closure.contains(&omega));

    // `m_client` finds `MNat`, `designation + at MNat`, and `instance MCmp<MNat>`.
    assert!(matches!(idx.resolve_bare(client, "MNat"), LookupOutcome::Found(_)));
    assert_eq!(idx.designation_candidates(client, OpFixity::Infix, "+", Some("MNat")).len(), 1);
    assert_eq!(idx.instance_candidates(client, "MCmp", Some("MNat")).len(), 1);

    let _ = std::fs::remove_dir_all(&dir);
}
