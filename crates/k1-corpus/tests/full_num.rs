#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/full/num");

// All target files use column-zero headers. Parse names and categories
// separately from bodies (legacy terms are outside the v2 grammar).
fn port_name<'a>(file: &str, name: &'a str) -> &'a str {
    match (file, name) {
        ("bounded_int", "SubInt::as_sub_repr") => "as_sub_repr_int",
        ("bounded_int", "SubInt::fits") => "fits_int",
        ("bounded_int", "SubInt::zero") => "zero_int",
        ("bounded_int", "IntArith::lt_bit") => "lt_bit_int",
        ("bounded_int", "IntArith::lt_reflects") => "lt_reflects_int",
        ("bounded_int", "IntArith::add_checked") => "add_checked_int",
        ("bounded_int", "IntArith::sub_checked") => "sub_checked_int",
        ("bounded_int", "IntArith::mul_checked") => "mul_checked_int",
        ("nat", "Nat::not_succ_le_zero") => "succ_not_le_zero",
        ("nat", "Nat::le_succ_succ") => "lift_le",
        ("nat", "Nat::le_of_succ_succ") => "lower_le",
        ("int", "Int::cong") => "icong",
        ("int", "Int::add") => "iadd",
        ("int", "Int::sub") => "isub",
        ("int", "Int::add_comm") => "iadd_comm",
        ("int", "Int::add_assoc") => "iadd_assoc",
        ("int", "Int::sub_self") => "isub_self",
        ("int", "Int::sub_zero") => "isub_zero",
        ("int", "Int::mul") => "imul",
        ("int", "DivMod") => "IntDivMod",
        ("int", "Int::divmod") => "idivmod",
        ("int", "Int::div") => "idiv",
        ("int", "Int::mod") => "imod",
        ("int", "Int::mul_comm") => "imul_comm",
        ("int", "Int::mul_zero") => "imul_zero",
        ("int", "Int::mul_assoc") => "imul_assoc",
        ("int", "Int::mul_shuffle") => "imul_shuffle",
        ("int", "Int::Same") => "iSame",
        ("int", "Int::Le") => "iLe",
        ("int", "Int::Lt") => "iLt",
        ("int", "Int::le_refl") => "ile_refl",
        ("int", "Int::le_trans") => "ile_trans",
        ("int", "Int::le_antisym") => "ile_antisym",
        ("int", "Int::le_total") => "ile_total",
        ("int", "Int::le_dec") => "ile_dec",
        ("int", "Int::same") => "isame",
        ("int", "Int::leb") => "ileb",
        ("int", "Int::same_self") => "isame_self",
        ("int", "Int::same_sound") => "isame_sound",
        ("int", "Int::ne_of_same") => "ine_of_same",
        ("int", "Int::same_reflects") => "isame_reflects",
        ("int", "Int::le_of_leb") => "ile_of_leb",
        ("int", "Int::not_le_of_leb") => "inot_le_of_leb",
        ("int", "Int::leb_reflects") => "ileb_reflects",
        ("int", "Int::le_of_not_le") => "ile_of_not_le",
        ("int", "Int::lt_irrefl") => "ilt_irrefl",
        ("int", "Int::le_of_lt") => "ile_of_lt",
        ("int", "Int::lt_trichotomy") => "ilt_trichotomy",
        ("int", "Int::lt_trans") => "ilt_trans",
        ("int", "Int::lt_of_lt_of_le") => "ilt_of_lt_of_le",
        ("int", "Int::lt_of_le_of_ne") => "ilt_of_le_of_ne",
        ("int", "Int::le_of_not_lt") => "ile_of_not_lt",
        ("int", "Int::lt_of_not_le") => "ilt_of_not_le",
        ("int", "Int::max") => "imax",
        ("int", "Int::min") => "imin",
        ("int", "Int::le_max_l") => "ile_max_l",
        ("int", "Int::le_max_r") => "ile_max_r",
        ("int", "Int::min_le_l") => "imin_le_l",
        ("int", "Int::min_le_r") => "imin_le_r",
        ("int", "Int::max_le") => "imax_le",
        ("int", "Int::le_min") => "ile_min",
        ("int", "Int::max_eq_r") => "imax_eq_r",
        ("int", "Int::min_eq_l") => "imin_eq_l",
        ("int", "Int::max_eq_l") => "imax_eq_l",
        ("int", "Int::min_eq_r") => "imin_eq_r",
        ("int", "Int::same_refl") => "isame_refl",
        ("int", "Int::same_sym") => "isame_sym",
        ("int", "Int::same_trans") => "isame_trans",
        ("int", "Int::div_zero") => "idiv_zero",
        ("int", "mod_zero") => "imod_zero",
        ("int", "Int::Divides") => "iDivides",
        ("int", "Int::shr") => "ishr",
        ("int", "Int::ModEq") => "iModEq",
        ("int", "Int::modeq_refl") => "imodeq_refl",
        ("rat", "Rat::Same") => "rSame",
        ("rat", "Decimal::lit") => "decimal_lit",
        ("rat", "Decimal::rat") => "decimal_rat",
        ("rat", "HexFloat::lit") => "hex_lit",
        ("rat", "HexFloat::rat") => "hex_rat",
        ("rat", "Rat::add") => "radd",
        ("rat", "Rat::mul") => "rmul",
        ("rat", "Rat::neg") => "rneg",
        ("rat", "Rat::neg_respects") => "rneg_respects",
        ("rat", "Rat::mul_respects") => "rmul_respects",
        ("rat", "Rat::add_comm") => "radd_comm",
        ("rat", "Rat::mul_comm") => "rmul_comm",
        ("rat", "Rat::mul_assoc") => "rmul_assoc",
        ("rat", "Rat::add_zero") => "radd_zero",
        ("rat", "Rat::zero_add") => "rzero_add",
        ("rat", "Rat::mul_one") => "rmul_one",
        ("rat", "Rat::add_neg") => "radd_neg",
        ("rat", "Rat::Le") => "rLe",
        ("rat", "Rat::le_refl") => "rle_refl",
        ("rat", "Rat::le_total") => "rle_total",
        ("rat", "Rat::Lt") => "rLt",
        ("rat", "Rat::le_dec") => "rle_dec",
        ("rat", "Rat::le_of_lt") => "rle_of_lt",
        ("rat", "Rat::lt_irrefl") => "rlt_irrefl",
        ("rat", "Rat::lt_of_not_le") => "rlt_of_not_le",
        ("rat", "Rat::le_of_not_lt") => "rle_of_not_lt",
        ("rat", "Rat::lt_trichotomy") => "rlt_trichotomy",
        ("rat", "Rat::sub") => "rsub",
        ("rat", "Rat::neg_neg") => "rneg_neg",
        ("rat", "Rat::abs") => "rabs",
        ("rat", "Rat::abs_nonneg") => "rabs_nonneg",
        ("rat", "Rat::abs_neg") => "rabs_neg",
        ("rat", "Rat::abs_mul") => "rabs_mul",
        ("rat", "Rat::zero_mul") => "rzero_mul",
        ("rat", "Rat::pow") => "rpow",
        ("rat", "Rat::pow_zero") => "rpow_zero",
        ("rat", "Rat::pow_one") => "rpow_one",
        ("rat", "Rat::one_mul") => "rone_mul",
        ("rat", "Rat::neg_add_self") => "rneg_add_self",
        ("rat", "Rat::div") => "rdiv",
        ("nat", "Nat::wlog_le") => "nwlog_le",
        ("int", "Int::mul_add_distr") => "imul_add_distr",
        ("int", "Int::add_mul_distr") => "iadd_mul_distr",
        ("int", "Int::add_le_mono_r") => "iadd_le_mono_r",
        ("int", "Int::add_le_mono_l") => "iadd_le_mono_l",
        ("int", "Int::add_le_mono") => "iadd_le_mono",
        ("int", "Int::mul_le_mono_r") => "imul_le_mono_r",
        ("int", "Int::mul_nonneg") => "imul_nonneg",
        ("int", "Int::mul_le_mono_l") => "imul_le_mono_l",
        ("int", "Int::mul_lt_mono_r") => "imul_lt_mono_r",
        ("int", "Int::mul_lt_mono_l") => "imul_lt_mono_l",
        ("int", "Int::lt_of_mul_lt_mul_l") => "ilt_of_mul_lt_mul_l",
        ("int", "Int::div_mul_add_mod") => "idiv_mul_add_mod",
        ("int", "Int::mul_cancel_l") => "imul_cancel_l",
        ("int", "Int::mul_cancel_r") => "imul_cancel_r",
        ("int", "Int::mul_pos") => "imul_pos",
        ("int", "Int::mul_neg") => "imul_neg",
        ("int", "Int::shr_mul_le") => "ishr_mul_le",
        ("int", "Int::add_left_comm") => "iadd_left_comm",
        ("int", "Int::modeq_symm") => "imodeq_symm",
        ("int", "Int::modeq_trans") => "imodeq_trans",
        ("int", "Int::modeq_add") => "imodeq_add",
        ("int", "Int::modeq_mul_l") => "imodeq_mul_l",
        ("int", "Int::modeq_mul") => "imodeq_mul",
        ("int", "Int::modeq_ofNat") => "imodeq_ofNat",
        ("rat", "Rat::add_respects") => "radd_respects",
        ("rat", "Rat::add_assoc") => "radd_assoc",
        ("rat", "Rat::mul_add_distr") => "rmul_add_distr",
        ("rat", "Rat::le_trans") => "rle_trans",
        ("rat", "Rat::wlog_le") => "rwlog_le",
        ("rat", "Rat::le_respects") => "rle_respects",
        ("rat", "Rat::add_le_mono_r") => "radd_le_mono_r",
        ("rat", "Rat::mul_nonneg") => "rmul_nonneg",
        ("rat", "Rat::lt_respects") => "rlt_respects",
        ("rat", "Rat::lt_of_lt_of_le") => "rlt_of_lt_of_le",
        ("rat", "Rat::lt_of_le_of_lt") => "rlt_of_le_of_lt",
        ("rat", "Rat::lt_trans") => "rlt_trans",
        ("rat", "Rat::sub_respects") => "rsub_respects",
        ("rat", "Rat::neg_add") => "rneg_add",
        ("rat", "Rat::add_neg_cancel_r") => "radd_neg_cancel_r",
        ("rat", "Rat::wlog_nonneg") => "rwlog_nonneg",
        ("rat", "Rat::add_le_mono_l") => "radd_le_mono_l",
        ("rat", "Rat::add_le_mono") => "radd_le_mono",
        ("rat", "Rat::le_abs") => "rle_abs",
        ("rat", "Rat::neg_le_abs") => "rneg_le_abs",
        ("rat", "Rat::abs_cases") => "rabs_cases",
        ("rat", "Rat::mul_le_mono_r") => "rmul_le_mono_r",
        ("rat", "Rat::mul_lt_mono_r") => "rmul_lt_mono_r",
        ("rat", "Rat::mul_le_mono_l") => "rmul_le_mono_l",
        ("rat", "Rat::mul_lt_mono_l") => "rmul_lt_mono_l",
        ("rat", "Rat::mul_pos") => "rmul_pos",
        ("rat", "Rat::pos_of_mul_pos") => "rpos_of_mul_pos",
        ("rat", "Rat::lt_of_mul_lt_mul_l") => "rlt_of_mul_lt_mul_l",
        ("rat", "Rat::add_left_comm") => "radd_left_comm",
        ("rat", "Rat::sub_add_cancel") => "rsub_add_cancel",
        ("rat", "Rat::sub_le_of_le_add") => "rsub_le_of_le_add",
        ("rat", "Rat::mul_zero") => "rmul_zero",
        ("rat", "Rat::add_mul_distr") => "radd_mul_distr",
        ("rat", "Rat::sq_nonneg") => "rsq_nonneg",
        ("rat", "Rat::abs_of_nonneg") => "rabs_of_nonneg",
        ("rat", "Rat::div_one") => "rdiv_one",
        ("rat", "Rat::le_div_of_mul_le") => "rle_div_of_mul_le",
        ("creal_lipschitz", "RatLip::scaled") => "cscaled",
        _ => name.rsplit("::").next().unwrap(),
    }
}

fn coverage(file: &files::Source, ast: &heather_syntax_v2::Ast<'_>) {
    use std::collections::BTreeMap;
    let mut declarations = BTreeMap::new();
    for d in &ast.decls {
        let (header, kind) = match &d.kind.item {
            Item::Import(..) | Item::Register(..) => continue,
            Item::Theorem(h, ..) => (h, "theorem"),
            Item::Fn(h, ..) => (h, "fn"),
            Item::Inductive(h, ..) | Item::Struct(h, ..) => (h, "data"),
            _ => panic!("unexpected declaration in {}", file.name),
        };
        assert!(declarations.insert(ast[header.name.kind], kind).is_none());
    }
    let proofs = declarations.values().filter(|&&k| k == "theorem").count();
    let loc = file.text.lines().count();
    let count = declarations.len();
    if file.name == "entry" {
        eprintln!("{} {loc} LOC {count} decls {proofs} thms", file.name);
        return;
    }
    let path = Path::new(ROOT)
        .join("../../../../lib/std/num")
        .join(format!("{}.hthr", file.name));
    let legacy = fs::read_to_string(path).unwrap();
    let (mut total, mut mapped) = (0, 0);
    for line in legacy.lines() {
        let line = line.strip_prefix("evidence ").unwrap_or(line);
        let Some((tag, rest)) = line.split_once(' ') else {
            continue;
        };
        let kind = match tag {
            "fn" | "def" => "fn",
            "theorem" => "theorem",
            "record" | "class" | "inductive" => "data",
            _ => continue,
        };
        let name = rest
            .split(['(', '<', ' '])
            .next()
            .unwrap()
            .trim_end_matches(':');
        total += 1;
        if let Some(actual) = declarations.remove(port_name(&file.name, name)) {
            assert_eq!(actual, kind, "{}: {name}", file.name);
            mapped += 1;
        }
    }
    let expected = match file.name.as_str() {
        "numbers" => (0, 0),
        "sub_repr" => (3, 3),
        "bounded" => (30, 30),
        "bounded_int" => (28, 28),
        "nat" => (341, 341),
        "int" => (220, 220),
        "creal_lipschitz" => (13, 13),
        "rat" => (377, 377),
        _ => panic!("unexpected module {}", file.name),
    };
    assert_eq!((mapped, total), expected, "{}", file.name);
    if file.name == "numbers" {
        assert_eq!(file.imports, ["nat", "int", "rat"]);
    }
    eprintln!(
        "{} {} -> {loc} LOC {count} decls {proofs} thms {mapped}/{total} mapped",
        file.name,
        legacy.lines().count()
    );
}

fn project(bench: bool) {
    let root = Path::new(ROOT);
    let entry = root.join("entry.hthr");
    let sources = files::discover(&entry, Some(root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = arena::Module::default();
    let mut decls = Vec::new();
    assert_eq!(sources.len(), 9);
    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        assert!(
            !ast.decls
                .iter()
                .any(|d| matches!(d.kind.item, Item::Axiom(..)))
        );
        for bad in ["sorry", "defer", "axiom"] {
            assert!(!file.text.contains(bad));
        }
        ast.roots.drain(..file.imports.len());
        coverage(&file, &ast);
        module
            .extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
    }
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.env().len());
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
    eprintln!("{} globals {} bytes", env.len(), bytes.len());
    decisions(&module, &env, bench);
    let dir = std::env::temp_dir().join(format!("k1-full-num-{}-{bench}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("entry.k1w"), bytes).unwrap();
    let status = std::process::Command::new("bash")
        .arg("tests/support/full_num_cache.sh")
        .arg(ROOT)
        .arg(&dir)
        .arg(if bench { "bench" } else { "test" })
        .status()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(status.success());
}

#[test]
fn full_num() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(false))
        .unwrap()
        .join()
        .unwrap();
}

const PROBLEMS: &[&str] = &[
    "nat_product",
    "nat_root",
    "int_product",
    "int_remainder",
    "bounded_sum",
    "word_wrap",
    "bounded_clamp",
    "rational_sum",
    "rational_midpoint",
    "rational_recip_zero",
];

fn decisions(module: &arena::Module, env: &heather_k1::Env, bench: bool) {
    use heather_k1::Node::Const;
    let global = |name: &str| Const(module.lookup(name).unwrap(), vec![]).expr();
    for &name in PROBLEMS {
        let call = global(name);
        let answer = global("True");
        let mut times = Vec::new();
        for round in 0..=if bench { 5 } else { 0 } {
            let start = std::time::Instant::now();
            let value = env
                .whnf(0, &call, 100_000_000)
                .unwrap_or_else(|err| panic!("{name}: {err:?}"));
            let elapsed = start.elapsed().as_nanos();
            assert_eq!(value, answer, "{name}");
            if round > 0 {
                times.push(elapsed);
            } else {
                eprintln!("{name} first ns {elapsed}");
            }
        }
        if bench {
            times.sort_unstable();
            eprintln!("{name} median {:.6} ms", times[2] as f64 / 1e6);
        }
    }
}

#[test]
#[ignore = "release cache, independent replay and K1 evaluation benchmark"]
fn full_num_bench() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(true))
        .unwrap()
        .join()
        .unwrap();
}
