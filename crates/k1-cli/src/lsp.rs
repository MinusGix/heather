//! `heather lsp`: start the language server (supervisor + capped worker).
use super::{Args, library, project};
use heather_k1_lsp::{Resolver, supervisor::{self, SupervisorConfig}, worker::{self, WorkerConfig}};
use heather_k1_modules::files::Roots;
use std::{env, path::{Path, PathBuf}};

struct CliResolver;

impl Resolver for CliResolver {
    fn resolve(&self, file: &Path) -> Result<(Roots, Option<PathBuf>), String> {
        let dir = file.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let dir = dir.canonicalize().unwrap_or_else(|_| dir.to_owned());
        if let Some(proj_dir) = project::folder(&dir) {
            let proj = project::Project::find(&proj_dir)?.ok_or(project::NO_PROJECT)?;
            let roots = proj.roots()?;
            let cache = proj.target().join("cache");
            return Ok((roots, Some(cache)));
        }
        let start = dir.ancestors().find(|d| library::is_library(d)).unwrap_or(&dir);
        let roots = Roots::new(start, &library::find())?;
        Ok((roots, None))
    }

    fn library_dir(&self) -> Option<PathBuf> {
        library::find().ok()
    }
}

fn parse_u64_opt(args: &Args, flag: &str, env_var: &str, default: u64) -> Result<u64, String> {
    if let Some(raw) = args.get(flag) {
        return raw.parse::<u64>().map_err(|_| format!("invalid {flag}: {raw} (expected a positive integer)"));
    }
    if let Ok(raw) = env::var(env_var) && !raw.is_empty() {
        return raw.parse::<u64>().map_err(|_| format!("invalid {env_var}: {raw} (expected a positive integer)"));
    }
    Ok(default)
}

fn parse_timeout_ms(args: &Args, flag: &str, env_var: &str, default_secs: f64) -> Result<u64, String> {
    let raw = if let Some(v) = args.get(flag) {
        Some(v.to_owned())
    } else {
        env::var(env_var).ok().filter(|v| !v.is_empty())
    };
    let secs = match raw {
        Some(s) => s
            .parse::<f64>()
            .ok()
            .filter(|v| v.is_finite() && *v >= 0.0)
            .ok_or_else(|| format!("invalid {flag}: {s} (expected a nonnegative number of seconds)"))?,
        None => default_secs,
    };
    Ok((secs * 1000.0).round() as u64)
}

pub fn run(args: &Args) -> Result<(), String> {
    if !args.paths.is_empty() {
        return Err("`heather lsp` takes no file arguments".into());
    }
    let timeout_ms = parse_timeout_ms(args, "--timeout-secs", "HEATHER_LSP_TIMEOUT_SECS", 30.0)?;
    if args.has("--worker") {
        let resolver = CliResolver;
        return worker::run(
            &resolver,
            WorkerConfig {
                cache: args.get("--cache").map(PathBuf::from),
                supervised: args.has("--supervised"),
                timeout_ms,
            },
        );
    }
    let executable = env::current_exe().map_err(|e| format!("cannot locate heather binary: {e}"))?;
    let memory_gib = parse_u64_opt(args, "--memory-gib", "HEATHER_LSP_MEMORY_GIB", 8)?;
    let cache = args.get("--cache").map(PathBuf::from);
    supervisor::run(SupervisorConfig { executable, memory_gib, timeout_ms, cache })
}
