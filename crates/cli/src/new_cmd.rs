//! `heather new` and `heather init`: create standalone Heather projects
//! (docs/infrastructure/projects-and-packaging-design.md §6, §11).
//!
//! Zero-flag default is a hybrid starter (`src/main.hthr` with a small
//! `owned fn main` and a theorem about it, plus `[targets.main]` marked
//! `optional = true` so deleting `main` never breaks `heather check`).
//! Optional template flags (`--bin`, `--math`, `--lib`, `--dropin`) pick
//! specialized starters. Never prompts and never overwrites existing files.

use std::path::{Path, PathBuf};

use crate::args::CliError;
use crate::project;
use crate::toolchain;

/// Which starter template to generate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Template {
    /// Zero-flag default: hybrid `owned fn main` + theorem, `optional = true`.
    Hybrid,
    /// Executable starter (`src/main.hthr`, required `[targets.main]`).
    Bin,
    /// Pure proof/math starter (`src/<mod>.hthr`, no `[targets]`).
    Math,
    /// Package-root library starter (`src/<mod>.hthr` + `src/<mod>/helpers.hthr`).
    Lib,
    /// System V `.s` drop-in export starter (`kind = "asm"` + spec theorem).
    Dropin,
}

pub struct Request {
    pub dir: PathBuf,
    pub name: Option<String>,
    pub template: Template,
    pub init: bool,
}

/// Convert a package name like `"my-project"` into a valid Heather module
/// identifier (`"my_project"`).
pub fn module_ident(name: &str) -> Result<String, CliError> {
    let raw: String = name
        .chars()
        .map(|c| if c == '-' { '_' } else { c.to_ascii_lowercase() })
        .collect();
    if raw.is_empty()
        || raw.starts_with(|c: char| c.is_ascii_digit())
        || !raw.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err(CliError::new(
            "cli/bad-value",
            format!("`{name}` cannot be turned into a Heather module name (use letters, digits, `-`, or `_`, not starting with a digit)"),
        ));
    }
    Ok(raw)
}

/// Execute `heather new` or `heather init`, returning a concise human summary.
pub fn create(req: &Request) -> Result<String, CliError> {
    let dir = &req.dir;
    let abs = if dir.is_absolute() {
        dir.clone()
    } else {
        std::env::current_dir()
            .map_err(|e| CliError::new("cli/io", format!("cannot read working directory: {e}")))?
            .join(dir)
    };
    let manifest_path = abs.join(project::FILE);
    if req.init {
        if manifest_path.exists() {
            return Err(CliError::new(
                "cli/already-exists",
                format!("{} already exists", manifest_path.display()),
            ));
        }
        std::fs::create_dir_all(&abs).map_err(|e| {
            CliError::new("cli/io", format!("cannot create `{}`: {e}", abs.display()))
        })?;
    } else {
        if abs.exists() && std::fs::read_dir(&abs).is_ok_and(|mut it| it.next().is_some()) {
            return Err(CliError::new(
                "cli/already-exists",
                format!("destination `{}` already exists and is not empty", dir.display()),
            ));
        }
        std::fs::create_dir_all(&abs).map_err(|e| {
            CliError::new("cli/io", format!("cannot create `{}`: {e}", abs.display()))
        })?;
    }

    let pkg_name = match &req.name {
        Some(n) => n.trim().to_string(),
        None => abs
            .file_name()
            .and_then(|s| s.to_str())
            .filter(|s| !s.is_empty())
            .ok_or_else(|| CliError::new("cli/bad-value", "cannot infer package name from directory; pass `--name <name>`".into()))?
            .to_string(),
    };
    let mod_name = module_ident(&pkg_name)?;
    let heather_ver = toolchain::VERSION;

    let manifest = manifest_text(&pkg_name, &mod_name, heather_ver, req.template);
    write_new(&manifest_path, &manifest)?;

    let gitignore = abs.join(".gitignore");
    if !gitignore.exists() {
        write_new(&gitignore, "target/\n.heather/\n")?;
    }

    let src_dir = abs.join("src");
    let mut wrote_source = false;
    let starter_is_empty_dir = !src_dir.exists()
        || std::fs::read_dir(&src_dir).is_ok_and(|mut it| it.next().is_none());

    if !req.init || starter_is_empty_dir {
        std::fs::create_dir_all(&src_dir).map_err(|e| {
            CliError::new("cli/io", format!("cannot create `{}`: {e}", src_dir.display()))
        })?;
        match req.template {
            Template::Hybrid => {
                write_if_missing(&src_dir.join("main.hthr"), HYBRID_MAIN)?;
                wrote_source = true;
            }
            Template::Bin => {
                write_if_missing(&src_dir.join("main.hthr"), BIN_MAIN)?;
                wrote_source = true;
            }
            Template::Math => {
                write_if_missing(&src_dir.join(format!("{mod_name}.hthr")), MATH_STARTER)?;
                wrote_source = true;
            }
            Template::Lib => {
                let pkg_dir = src_dir.join(&mod_name);
                std::fs::create_dir_all(&pkg_dir).map_err(|e| {
                    CliError::new("cli/io", format!("cannot create `{}`: {e}", pkg_dir.display()))
                })?;
                write_if_missing(&src_dir.join(format!("{mod_name}.hthr")), LIB_ROOT)?;
                write_if_missing(&pkg_dir.join("helpers.hthr"), LIB_HELPERS)?;
                wrote_source = true;
            }
            Template::Dropin => {
                write_if_missing(&src_dir.join(format!("{mod_name}.hthr")), DROPIN_STARTER)?;
                wrote_source = true;
            }
        }
    }

    let verb = if req.init { "Initialized" } else { "Created" };
    let mut msg = format!("{verb} Heather project `{pkg_name}` in {}\n", dir.display());
    msg.push_str(&format!("  heather = \"{heather_ver}\" (in {})\n", project::FILE));
    if wrote_source {
        msg.push_str("\nNext:\n");
        if !req.init {
            msg.push_str(&format!("  cd {}\n", dir.display()));
        }
        msg.push_str("  heather check\n");
        match req.template {
            Template::Hybrid | Template::Bin => {
                msg.push_str("  heather run\n");
            }
            Template::Dropin => {
                msg.push_str(&format!("  heather build {mod_name}\n"));
            }
            Template::Math | Template::Lib => {
                msg.push_str("  heather verify\n");
            }
        }
    }
    Ok(msg)
}

fn manifest_text(pkg_name: &str, mod_name: &str, heather_ver: &str, template: Template) -> String {
    let mut out = format!(
        "[package]\nname = \"{pkg_name}\"\nversion = \"0.1.0\"\nheather = \"{heather_ver}\"\n\n[paths]\nsrc = \"src\"\n"
    );
    match template {
        Template::Hybrid => {
            out.push_str(
                "\n# Optional default executable target. Deleting `main` in `src/main.hthr`\n\
                 # (or removing this section) leaves `heather check` working cleanly.\n\
                 [targets.main]\nentry = \"main::main\"\nkind = \"elf\"\noptional = true\n",
            );
        }
        Template::Bin => {
            out.push_str("\n[targets.main]\nentry = \"main::main\"\nkind = \"elf\"\n");
        }
        Template::Dropin => {
            out.push_str(&format!(
                "\n# Emits a System V `.s` file and checked certificate for C/Rust linking.\n\
                 [targets.{mod_name}]\nentry = \"{mod_name}::add_u64\"\nkind = \"asm\"\n"
            ));
        }
        Template::Math | Template::Lib => {
            out.push_str(
                "\n# Add `[targets.<name>]` entries whenever you want compiled ELF or `.s` outputs.\n",
            );
        }
    }
    out
}

fn write_new(path: &Path, contents: &str) -> Result<(), CliError> {
    std::fs::write(path, contents).map_err(|e| {
        CliError::new("cli/io", format!("cannot write `{}`: {e}", path.display()))
    })
}

fn write_if_missing(path: &Path, contents: &str) -> Result<(), CliError> {
    if !path.exists() {
        write_new(path, contents)?;
    }
    Ok(())
}

const HYBRID_MAIN: &str = "\
import bitvec;
import owned;

// Executable entry point (`heather run` or `heather build`).
// Delete this function freely if this project becomes pure proofs/math.
owned fn main(x: u64) → u64 {
    x + 1
}

// A proof checked alongside the compiled code.
theorem main_zero(): main(0) = 1 { refl }
";

const BIN_MAIN: &str = "\
import bitvec;
import owned;

owned fn main(x: u64) → u64 {
    x + 1
}

theorem main_zero(): main(0) = 1 { refl }
";

const MATH_STARTER: &str = "\
import logic;
import nat;
import algebra;
import tactic;
import ring;

// 0 + 1 + … + n.
fn Nat::triangle(self n: Nat) → Nat {
    match n {
        Zero => 0,
        Succ(k) => k.triangle() + n,
    }
}

theorem Nat::triangle_closed(self n: Nat): 2 * n.triangle() = n * (n + 1) {
    match n {
        Zero => refl,
        Succ(k) => calc {
            2 * Succ(k).triangle() = 2 * (k.triangle() + Succ(k)) := refl,
            = Succ(k) * (Succ(k) + 1) := ring(k.triangle_closed()),
        },
    }
}
";

const LIB_ROOT: &str = "\
// Package root: `<pkg>.hthr` beside `<pkg>/` gives submodules canonical
// paths (`<pkg>::helpers`) without polluting global flat names.
export import self::helpers;
";

const LIB_HELPERS: &str = "\
import nat;

fn double(n: Nat) → Nat {
    n + n
}

theorem double_zero(): double(0) = 0 { refl }
";

const DROPIN_STARTER: &str = "\
import bitvec;
import owned;

// Compiled to System V x86-64 assembly with a kernel-checked certificate.
owned fn add_u64(a, b: u64) → u64 {
    a + b
}

theorem add_u64_example(): add_u64(20, 22) = 42 { refl }
";

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sanitizes_module_idents() {
        assert_eq!(module_ident("my-proj").unwrap(), "my_proj");
        assert_eq!(module_ident("FooBar2").unwrap(), "foobar2");
        assert!(module_ident("123bad").is_err());
        assert!(module_ident("").is_err());
    }

    #[test]
    fn creates_all_templates_and_manifests_parse() {
        let base = std::env::temp_dir().join(format!("heather-new-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        for (sub, tmpl) in [
            ("hybrid", Template::Hybrid),
            ("bin-app", Template::Bin),
            ("math-lib", Template::Math),
            ("pkg-lib", Template::Lib),
            ("c-dropin", Template::Dropin),
        ] {
            let dir = base.join(sub);
            create(&Request { dir: dir.clone(), name: None, template: tmpl, init: false }).unwrap();
            let proj = project::discover(&dir).unwrap().expect("heather.toml parsed");
            assert_eq!(proj.name, sub);
            assert_eq!(proj.heather.as_deref(), Some(toolchain::VERSION));
            assert!(dir.join(".gitignore").is_file());
        }
        assert!(base.join("pkg-lib/src/pkg_lib.hthr").is_file());
        assert!(base.join("pkg-lib/src/pkg_lib/helpers.hthr").is_file());
        let _ = std::fs::remove_dir_all(&base);
    }
}
