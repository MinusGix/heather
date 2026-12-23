#![forbid(unsafe_code)]

#[path = "../../k1-modules/src/files.rs"]
mod files;
#[path = "support/library.rs"]
mod library;
#[path = "support/scopes.rs"]
mod scopes;

use heather_elab_v2_arena::Module;
use heather_k1::{Decl, Env, wire::Limits};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path};

fn check(package: &str, expected: (usize, usize, usize)) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let entry = root.join("std").join(format!("{package}.hthr"));
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    let exact = format!("std::{}", package.replace('/', "::"));
    let prefix = format!("{exact}::");
    let mut module = Module::with_interning(true);
    let mut reference = Env::default();
    let mut scopes = scopes::Scopes::default();
    let mut counts = (0, 0);
    let mut local_files = 0;
    let mut creal = (0, 0);
    // A matching count alone would allow a central law to be replaced by a helper.
    let mut required = match package {
        "float" => vec![
            "nearest_even_same", "rounds_unique", "rounds_real_unique",
            "two_sum_in_range", "two_product_in_range",
            "p3109_encode_decode", "p3109_decode_encode", "series_enclose_auto_has",
            "round_signed_correct", "round_at_correct", "round_real_correct",
            "round_quot_correct", "round_rat_correct", "fproject_correct",
            "op_add_projects", "op_mul_projects", "op_fma_projects", "op_div_projects",
        ],
        "analysis" => vec![
            "UnifContOn::ivt_nonconst", "Contraction::fixed_point", "DerivOn::mul",
            "DerivOn::poly", "CReal::exp_rat_strict_mono", "CReal::atanh_strict_mono",
            "CReal::log_image_mono", "Deriv::quotient", "DerivOn::mean_value",
            "DerivOn::mono", "DerivOn::zero_const", "taylor_remainder",
            "exp_taylor_remainder", "taylor_polynomial_remainder", "reciprocal_taylor_remainder",
            "uniform_integral", "HasIntegral::bound", "integral_derivative", "derivative_integral",
            "HasIntegral::adjacent", "derivative_of_integral", "rat_uniform_integral",
        ],
        _ => Vec::new(),
    };
    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        scopes.enter(&mut module, &file.name, &file.imports, &mut ast);
        if file.name == exact || file.name.starts_with(&prefix) {
            local_files += 1;
            library::count(&ast, &mut counts);
            for (qualified, item) in library::named_items(&ast) {
                if matches!(item, Item::Theorem(..)) {
                    required.retain(|name| *name != qualified);
                }
            }
        } else if file.name == "std::num::creal" {
            library::count(&ast, &mut creal);
        }

        // Check the full import closure in both kernels, including generated declarations.
        let start = module.len();
        let mut batch = Vec::new();
        module
            .extend_with(&ast, |d| batch.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
        for (i, decl) in module
            .reference_batch(start, &batch)
            .unwrap()
            .iter()
            .enumerate()
        {
            assert!(
                !matches!(decl, Decl::Axiom { .. }),
                "axiom in {}",
                file.name
            );
            reference
                .add(decl, Limits::default().fuel)
                .unwrap_or_else(|e| panic!("{} declaration {}: {e:?}", file.name, i + 1));
        }
        assert_eq!(reference.len(), module.len());
    }
    eprintln!(
        "{package} {local_files} files, {counts:?} declarations and theorems, creal {creal:?}"
    );
    assert_eq!(creal, (228, 168), "shared CReal declarations and theorems");
    assert!(required.is_empty(), "missing {package} theorems {required:?}");
    assert_eq!((local_files, counts.0, counts.1), expected);
}

fn run(package: &'static str, expected: (usize, usize, usize)) {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(move || check(package, expected))
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn float() {
    run("float", (26, 1787, 1174));
}

#[test]
fn analysis() {
    run("analysis", (18, 451, 356));
}

#[test]
fn locale() {
    run("topology/locale", (8, 160, 75));
}

// Exercise the same dyadic truncation used to select a float significand.
// The CLI checks the generated theorems in both kernels before exporting
// shr via heather-k1-codegen and compiling the freestanding C99 object.
#[test]
fn native_dyadic_floor() {
    use std::{fmt::Write, process::Command};

    fn run_checked(command: &mut Command) {
        let output = command.output().unwrap();
        assert!(
            output.status.success(),
            "{command:?} failed with {}\n{}\n{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }

    let dir = std::env::temp_dir().join(format!("heather-dyadic-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let mut source = String::from("import std::num::nat;\n");
    let mut driver = String::from("#include \"kernel.h\"\nint main(void) {\n");
    for n in 0..=8 {
        for k in 0..=3 {
            // Each expected literal must first match div(n, pow(2, k))
            // by conversion in the conclusion of shr_eq_div.
            let q = n >> k;
            writeln!(
                source,
                "theorem grid_{n}_{k}(): shr({n}, {k}) == {q} = shr_eq_div({n}, {k});"
            )
            .unwrap();
            let case = 1 + 4 * n + k;
            writeln!(driver, "    if (shr({n}, {k}) != {q}) return {case};").unwrap();
        }
    }
    driver.push_str("    return 0;\n}\n");
    fs::write(dir.join("grid.hthr"), source).unwrap();
    fs::write(dir.join("driver.c"), driver).unwrap();

    run_checked(
        Command::new(env!("CARGO"))
            .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
            .args(["run", "--quiet", "--release", "--bin", "heather", "--", "build"])
            .arg(dir.join("grid.hthr"))
            .args(["--root", "lib", "--export", "shr", "--obj"])
            .arg(dir.join("kernel.o"))
            .arg("--header")
            .arg(dir.join("kernel.h")),
    );
    run_checked(Command::new("cc").current_dir(&dir).args([
        "-std=c99", "-Wall", "-Wextra", "-Werror", "driver.c", "kernel.o", "-o", "check",
    ]));
    run_checked(&mut Command::new(dir.join("check")));
    fs::remove_dir_all(&dir).unwrap();
}
