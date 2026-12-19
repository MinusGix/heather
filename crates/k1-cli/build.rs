// Module::extend drops the input Decl after Env::add. An Env cannot be
// serialized back to declarations (opaque proofs are erased). Until elab-v2
// exposes a declaration sink, build a CLI-private copy for wire output only.
// Keep the gate intact and fail the build if either insertion point changes.
use std::{env, fs, path::PathBuf};

fn main() -> std::io::Result<()> {
    let src = PathBuf::from("../elab-v2/src");
    println!("cargo:rerun-if-changed={}", src.display());
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    for entry in fs::read_dir(&src)? {
        let file = entry?;
        if file.file_name() != "lib.rs" && file.path().extension().is_some_and(|e| e == "rs") {
            fs::copy(file.path(), out.join(file.file_name()))?;
        }
    }
    let source = fs::read_to_string(src.join("lib.rs"))?;
    let mut code = source
        .strip_prefix("#![doc = include_str!(\"../README.md\")]")
        .unwrap()
        .to_owned();
    for (marker, extra) in [
        ("pub struct Module {", "pub decls: Vec<Decl>,"),
        ("self.env.add(&decl, WORK)?;", "self.decls.push(decl);"),
    ] {
        assert_eq!(
            code.matches(marker).count(),
            1,
            "elab-v2 changed at {marker}"
        );
        code = code.replace(marker, &format!("{marker}\n{extra}"));
    }
    fs::write(out.join("capture.rs"), code)
}
