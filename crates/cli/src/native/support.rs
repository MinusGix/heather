//! Native proof support library manifest and runtime discovery
//! (`docs/native/support-library-discovery.md`).
//!
//! `compile-x86`, `reflect`, and `warm-native` load this coherent corpus from
//! disk at run time rather than embedding the `.hthr` bytes with `include_str!`,
//! so editing `lib/` files does not recompile or relink `heather`.

use std::path::{Path, PathBuf};

use heather_cli::loader;

use super::resolve_in;

pub(super) const ENV_LIB_DIR: &str = "HEATHER_LIB_DIR";

/// Files whose presence under `<cwd>/lib` identifies a Heather library tree
/// (as opposed to an unrelated project's `lib/` directory).
const CWD_SENTINELS: &[&str] = &[
    "native/function_ir/function_ir_compile.hthr",
    "std/core/logic.hthr",
];

// The proof library loaded by `compile-x86`, `reflect`, and `warm-native`:
// the verified lowering's theorem, `function_ir_compile`, and everything it
// imports, in import order (issues/function-ir-verified-lowering.md, round 4).
// Generated from the imports: edit the roots on the marker, then run
// `scripts/lib-closures --fix` (issues/grind-closure-cost.md).
// lib-closure: as-loaded function_ir_compile function_ir_correct function_ir_export function_ir_borrows x86_64_asm_table function_ir_refusal function_ir_optimize function_ir_explain function_ir_identities
pub(super) const SUPPORT: &[(&str, &str)] = &[
    ("logic", "lib/std/core/logic.hthr"),
    ("bool", "lib/std/core/bool.hthr"),
    ("nat", "lib/std/num/nat.hthr"),
    ("option", "lib/std/core/option.hthr"),
    ("pair", "lib/std/core/pair.hthr"),
    ("list", "lib/std/data/list.hthr"),
    ("relation", "lib/std/relation/relation.hthr"),
    ("relation_props", "lib/std/relation/relation_props.hthr"),
    ("algebra_rel", "lib/std/algebra/algebra_rel.hthr"),
    ("algebra", "lib/std/algebra/algebra.hthr"),
    ("morphism", "lib/std/algebra/morphism.hthr"),
    ("int", "lib/std/num/int.hthr"),
    ("semiring", "lib/std/algebra/semiring.hthr"),
    ("omega", "lib/std/tactic/omega.hthr"),
    ("order", "lib/std/algebra/order.hthr"),
    ("char", "lib/std/text/char.hthr"),
    ("string", "lib/std/text/string.hthr"),
    ("mono_laws", "lib/std/tactic/mono_laws.hthr"),
    ("ring", "lib/std/tactic/ring.hthr"),
    ("linarith", "lib/std/tactic/linarith.hthr"),
    ("ordered_field", "lib/std/algebra/ordered_field.hthr"),
    ("common", "lib/std/core/common.hthr"),
    ("bitvec", "lib/std/bitvec/bitvec.hthr"),
    ("bitvec_nat", "lib/std/bitvec/bitvec_nat.hthr"),
    ("bitvec_signed", "lib/std/bitvec/bitvec_signed.hthr"),
    ("bitvec_div", "lib/std/bitvec/bitvec_div.hthr"),
    ("bitvec_resize", "lib/std/bitvec/bitvec_resize.hthr"),
    ("bitvec_count", "lib/std/bitvec/bitvec_count.hthr"),
    ("function_ir_operation", "lib/native/function_ir/function_ir_operation.hthr"),
    ("vector", "lib/std/data/vector.hthr"),
    ("bitvec_bytes", "lib/std/bitvec/bitvec_bytes.hthr"),
    ("bitvec_rotate", "lib/std/bitvec/bitvec_rotate.hthr"),
    ("list_window", "lib/std/data/list_window.hthr"),
    ("function_ir", "lib/native/function_ir/function_ir.hthr"),
    ("dec_set", "lib/std/data/set/dec_set.hthr"),
    ("set_solve", "lib/std/data/set/set_solve.hthr"),
    ("set_ops", "lib/std/data/set/set_ops.hthr"),
    ("bitvec_concat", "lib/std/bitvec/bitvec_concat.hthr"),
    ("bitvec_shift_nat", "lib/std/bitvec/bitvec_shift_nat.hthr"),
    ("simp_laws", "lib/std/tactic/simp_laws.hthr"),
    ("function_ir_eval", "lib/native/function_ir/function_ir_eval.hthr"),
    ("solver_laws", "lib/std/tactic/solver_laws.hthr"),
    ("when", "lib/std/core/when.hthr"),
    ("collection_api", "lib/std/data/collection_api.hthr"),
    ("nat_map", "lib/std/data/nat_map.hthr"),
    ("function_ir_state", "lib/native/function_ir/function_ir_state.hthr"),
    ("function_ir_writes", "lib/native/function_ir/function_ir_writes.hthr"),
    ("function_ir_views", "lib/native/function_ir/function_ir_views.hthr"),
    ("function_ir_run", "lib/native/function_ir/function_ir_run.hthr"),
    ("location", "lib/std/machine/location.hthr"),
    ("certified_lookup", "lib/std/data/certified_lookup.hthr"),
    ("x86_64", "lib/std/arch/x86_64/x86_64.hthr"),
    ("x86_64_block", "lib/std/arch/x86_64/x86_64_block.hthr"),
    ("x86_64_kept", "lib/std/arch/x86_64/x86_64_kept.hthr"),
    ("bitvec_ring", "lib/std/bitvec/bitvec_ring.hthr"),
    ("bitvec_reciprocal", "lib/std/bitvec/bitvec_reciprocal.hthr"),
    ("function_ir_operation_x86", "lib/native/function_ir/function_ir_operation_x86.hthr"),
    ("function_ir_lower", "lib/native/function_ir/function_ir_lower.hthr"),
    ("x86_64_fetch", "lib/std/arch/x86_64/x86_64_fetch.hthr"),
    ("x86_64_data_read", "lib/std/arch/x86_64/x86_64_data_read.hthr"),
    ("x86_64_memory_operand", "lib/std/arch/x86_64/x86_64_memory_operand.hthr"),
    ("transition", "lib/std/relation/transition.hthr"),
    ("x86_64_fetched_code", "lib/std/arch/x86_64/x86_64_fetched_code.hthr"),
    ("x86_64_layout", "lib/std/arch/x86_64/x86_64_layout.hthr"),
    ("x86_64_store", "lib/std/arch/x86_64/x86_64_store.hthr"),
    ("x86_64_stack", "lib/std/arch/x86_64/x86_64_stack.hthr"),
    ("x86_64_asm", "lib/std/arch/x86_64/x86_64_asm.hthr"),
    ("x86_64_asm_runs", "lib/std/arch/x86_64/x86_64_asm_runs.hthr"),
    ("result", "lib/std/core/result.hthr"),
    ("span_set", "lib/std/data/set/span_set.hthr"),
    ("memory", "lib/std/machine/memory.hthr"),
    ("x86_64_memory_contract", "lib/std/arch/x86_64/x86_64_memory_contract.hthr"),
    ("function_ir_lower_structured", "lib/native/function_ir/function_ir_lower_structured.hthr"),
    ("function_ir_lower_reads", "lib/native/function_ir/function_ir_lower_reads.hthr"),
    ("x86_64_memory_tiers", "lib/std/arch/x86_64/x86_64_memory_tiers.hthr"),
    ("function_ir_lower_views", "lib/native/function_ir/function_ir_lower_views.hthr"),
    ("x86_64_stack_runs", "lib/std/arch/x86_64/x86_64_stack_runs.hthr"),
    ("x86_64_frame", "lib/std/arch/x86_64/x86_64_frame.hthr"),
    ("function_ir_lower_calls", "lib/native/function_ir/function_ir_lower_calls.hthr"),
    ("function_ir_stage", "lib/native/function_ir/function_ir_stage.hthr"),
    ("function_ir_compile", "lib/native/function_ir/function_ir_compile.hthr"),
    ("function_ir_correct", "lib/native/function_ir/function_ir_correct.hthr"),
    ("function_ir_export", "lib/native/function_ir/function_ir_export.hthr"),
    ("function_ir_borrows", "lib/native/function_ir/function_ir_borrows.hthr"),
    ("x86_64_asm_table", "lib/std/arch/x86_64/x86_64_asm_table.hthr"),
    ("function_ir_spelled", "lib/native/function_ir/function_ir_spelled.hthr"),
    ("tactic", "lib/std/tactic/tactic.hthr"),
    ("derive", "lib/std/tactic/derive.hthr"),
    ("utf8", "lib/std/text/utf8.hthr"),
    ("function_ir_refusal", "lib/native/function_ir/function_ir_refusal.hthr"),
    ("function_ir_fresh", "lib/native/function_ir/function_ir_fresh.hthr"),
    ("function_ir_inline", "lib/native/function_ir/function_ir_inline.hthr"),
    ("function_ir_replay", "lib/native/function_ir/function_ir_replay.hthr"),
    ("function_ir_rule_sound", "lib/native/function_ir/function_ir_rule_sound.hthr"),
    ("function_ir_rule", "lib/native/function_ir/function_ir_rule.hthr"),
    ("function_ir_match", "lib/native/function_ir/function_ir_match.hthr"),
    ("function_ir_rules", "lib/native/function_ir/function_ir_rules.hthr"),
    ("function_ir_tidy", "lib/native/function_ir/function_ir_tidy.hthr"),
    ("function_ir_guard", "lib/native/function_ir/function_ir_guard.hthr"),
    ("function_ir_learn", "lib/native/function_ir/function_ir_learn.hthr"),
    ("function_ir_prune", "lib/native/function_ir/function_ir_prune.hthr"),
    ("function_ir_optimize", "lib/native/function_ir/function_ir_optimize.hthr"),
    ("function_ir_explain", "lib/native/function_ir/function_ir_explain.hthr"),
    ("function_ir_identities", "lib/native/function_ir/function_ir_identities.hthr"),
];

pub(super) struct LoadedSupport {
    pub(super) root: PathBuf,
    pub(super) modules: Vec<loader::Module>,
    pub(super) hashes: Vec<[u8; 32]>,
}

impl LoadedSupport {
    pub(super) fn names(&self) -> Vec<&str> {
        self.modules.iter().map(|m| m.name.as_str()).collect()
    }

    pub(super) fn find(&self, name: &str) -> Option<&loader::Module> {
        self.modules.iter().find(|m| m.name == name)
    }
}

/// Locate and load the native support library using the 4-step discovery order
/// (`docs/native/support-library-discovery.md`):
/// 1. Explicit `--support-dir <dir>`
/// 2. `HEATHER_LIB_DIR` environment variable (when `read_env` is true)
/// 3. Installed sibling layout `<exe>/../share/heather/lib`
/// 4. Working-directory `<cwd>/lib`
pub(super) fn load_support(
    cwd: &Path,
    explicit: Option<&Path>,
    read_env: bool,
) -> Result<LoadedSupport, String> {
    let env_dir = if read_env {
        std::env::var_os(ENV_LIB_DIR)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    } else {
        None
    };
    let exe = std::env::current_exe().ok();
    resolve_and_load(cwd, explicit, env_dir.as_deref(), exe.as_deref())
}

pub(super) fn resolve_and_load(
    cwd: &Path,
    explicit: Option<&Path>,
    env_dir: Option<&Path>,
    exe: Option<&Path>,
) -> Result<LoadedSupport, String> {
    if let Some(dir) = explicit {
        let root = resolve_in(cwd, dir);
        return load_from_root(&root, "--support-dir");
    }
    if let Some(dir) = env_dir.filter(|p| !p.as_os_str().is_empty()) {
        let root = resolve_in(cwd, dir);
        return load_from_root(&root, ENV_LIB_DIR);
    }
    let installed = exe
        .and_then(|p| p.parent())
        .and_then(|bin| bin.parent())
        .map(|prefix| prefix.join("share").join("heather").join("lib"));
    if let Some(dir) = &installed
        && dir.is_dir()
    {
        return load_from_root(dir, "installed layout (<exe>/../share/heather/lib)");
    }
    let cwd_lib = cwd.join("lib");
    if cwd_lib.is_dir() && CWD_SENTINELS.iter().any(|sub| cwd_lib.join(sub).exists()) {
        return load_from_root(&cwd_lib, "working-directory lib/");
    }
    let mut checked = Vec::new();
    if let Some(dir) = installed {
        checked.push(dir.display().to_string());
    }
    checked.push(cwd_lib.display().to_string());
    Err(format!(
        "native support library not found (pass --support-dir <lib-dir> or set {ENV_LIB_DIR}; checked: {})",
        checked.join(", ")
    ))
}

fn load_from_root(root: &Path, origin: &str) -> Result<LoadedSupport, String> {
    if !root.is_dir() {
        return Err(format!(
            "native support library from {origin} is not a directory: {} (pass --support-dir <lib-dir> or set {ENV_LIB_DIR})",
            root.display()
        ));
    }
    let mut modules = Vec::with_capacity(SUPPORT.len());
    let mut hashes = Vec::with_capacity(SUPPORT.len());
    for &(name, repo_rel) in SUPPORT {
        let sub = repo_rel.strip_prefix("lib/").unwrap_or(repo_rel);
        let disk_path = root.join(sub);
        let src = std::fs::read_to_string(&disk_path).map_err(|e| {
            format!(
                "native support library from {origin} at {} is missing `{sub}`: {e} (pass --support-dir <lib-dir> or set {ENV_LIB_DIR})",
                root.display()
            )
        })?;
        let hash = heather_cache::sha256::sha256(src.as_bytes());
        // Preserve the canonical logical `lib/...` path so lint profiles and
        // semantic-image keys match the library gate's store regardless of cwd
        // or installation prefix.
        modules.push(loader::Module {
            name: name.into(),
            path: PathBuf::from(repo_rel),
            src,
        });
        hashes.push(hash);
    }
    Ok(LoadedSupport { root: root.to_path_buf(), modules, hashes })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn write_stub_corpus(root: &Path, marker: &str) {
        for &(name, repo_rel) in SUPPORT {
            let sub = repo_rel.strip_prefix("lib/").unwrap_or(repo_rel);
            let p = root.join(sub);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, format!("// {marker} {name}\n")).unwrap();
        }
    }

    fn temp_dir(tag: &str) -> PathBuf {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("heather-support-test-{tag}-{}-{nonce}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn discovery_precedence_and_errors() {
        let base = temp_dir("prec");
        let explicit = base.join("explicit-lib");
        let env_lib = base.join("env-lib");
        let prefix = base.join("prefix");
        let installed = prefix.join("share/heather/lib");
        let fake_exe = prefix.join("bin/heather");
        let cwd = base.join("work");
        let cwd_lib = cwd.join("lib");
        std::fs::create_dir_all(fake_exe.parent().unwrap()).unwrap();
        write_stub_corpus(&explicit, "explicit");
        write_stub_corpus(&env_lib, "env");
        write_stub_corpus(&installed, "installed");
        write_stub_corpus(&cwd_lib, "cwd");

        // 1. Explicit --support-dir wins over everything.
        let s1 = resolve_and_load(&cwd, Some(&explicit), Some(&env_lib), Some(&fake_exe)).unwrap();
        assert_eq!(s1.root, explicit);
        assert!(s1.find("logic").unwrap().src.contains("explicit"));

        // 2. HEATHER_LIB_DIR wins over installed and cwd/lib.
        let s2 = resolve_and_load(&cwd, None, Some(&env_lib), Some(&fake_exe)).unwrap();
        assert_eq!(s2.root, env_lib);
        assert!(s2.find("logic").unwrap().src.contains("env"));

        // 3. Installed sibling <exe>/../share/heather/lib wins over cwd/lib.
        let s3 = resolve_and_load(&cwd, None, None, Some(&fake_exe)).unwrap();
        assert_eq!(s3.root, installed);
        assert!(s3.find("logic").unwrap().src.contains("installed"));

        // 4. Working-directory cwd/lib used when no installed sibling exists.
        let bare_exe = base.join("bare/bin/heather");
        let s4 = resolve_and_load(&cwd, None, None, Some(&bare_exe)).unwrap();
        assert_eq!(s4.root, cwd_lib);
        assert!(s4.find("logic").unwrap().src.contains("cwd"));

        // 5. Missing everywhere (including unrelated cwd/lib without sentinels) errors cleanly.
        let empty_cwd = base.join("empty");
        std::fs::create_dir_all(empty_cwd.join("lib")).unwrap();
        let err = resolve_and_load(&empty_cwd, None, None, Some(&bare_exe)).err().unwrap();
        assert!(err.contains("native support library not found"), "{err}");
        assert!(err.contains("--support-dir"), "{err}");
        assert!(err.contains("HEATHER_LIB_DIR"), "{err}");

        // 6. Explicit --support-dir pointing to a partial corpus fails loudly instead of falling through.
        let partial = base.join("partial-lib");
        write_stub_corpus(&partial, "partial");
        std::fs::remove_file(partial.join("native/function_ir/function_ir_compile.hthr")).unwrap();
        let err = resolve_and_load(&cwd, Some(&partial), Some(&env_lib), Some(&fake_exe)).err().unwrap();
        assert!(err.contains("--support-dir"), "{err}");
        assert!(err.contains("function_ir_compile.hthr"), "{err}");

        std::fs::remove_dir_all(&base).unwrap();
    }
}
