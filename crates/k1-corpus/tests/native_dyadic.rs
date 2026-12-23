#![forbid(unsafe_code)]
use std::{fs, path::Path};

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
