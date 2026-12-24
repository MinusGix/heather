use heather_k1::hash::HashSet;
use super::{Stage, check_target, help, publish};
use heather_k1_owned::{ALL, CompileCert, Kernel};
use std::{fs, io};

fn kernel(name: &str) -> Result<Kernel, String> {
    let name = match name {
        "sum_u64" => "sum",
        "copy_u64" => "copy_slice",
        other => other,
    };
    ALL.into_iter().find(|k| k.name() == name).ok_or_else(|| {
        let names = ALL.map(Kernel::name).join(", ");
        format!("unknown kernel '{name}'. Supported kernels: {names}")
    })
}

#[derive(Default)]
struct Options<'a> {
    obj: Option<&'a str>,
    header: Option<&'a str>,
    c: Option<&'a str>,
    cert: Option<&'a str>,
    json: bool,
    oracle: bool,
}

fn parse<'a>(mut args: &[&'a str], verifying: bool) -> Result<Options<'a>, String> {
    let command = if verifying { "verify-cert" } else { "build" };
    let mut opts = Options::default();
    while let [flag, rest @ ..] = args {
        let slot = match *flag {
            "--obj" => &mut opts.obj,
            "--header" if !verifying => &mut opts.header,
            "--emit-c" => &mut opts.c,
            "--cert" => &mut opts.cert,
            "--oracle" if verifying && !opts.oracle => {
                opts.oracle = true;
                args = rest;
                continue;
            }
            "--json" if verifying && !opts.json => {
                opts.json = true;
                args = rest;
                continue;
            }
            _ => return Err(help::hint(command, &format!("unexpected option {flag}"))),
        };
        let [value, tail @ ..] = rest else {
            return Err(help::hint(command, &format!("missing value for {flag}")));
        };
        if value.is_empty() || value.starts_with("--") || slot.replace(*value).is_some() {
            return Err(help::hint(command, &format!("missing value or duplicate option {flag}")));
        }
        args = tail;
    }
    Ok(opts)
}

// Compact CompileCert representation. The kernel fixes the ABI, loans and proof
// indices. Bind the three large byte arrays by digest and regenerate on replay.
fn manifest(cert: &CompileCert) -> String {
    format!(
        "heather-k1-owned-v2\nkernel={}\nsymbol={}\nroot={}\ndeclaration_sha256={}\nc_sha256={}\nobject_sha256={}\ntext_sha256={}\ntext_bytes={}\nproof_nodes={}\ntheorem={}\naxioms=0\nundefined_symbols=0\n",
        cert.kernel.name(), cert.symbol, cert.root, cert.declaration_hash,
        cert.c_sha256, cert.object_sha256, cert.text_sha256, cert.text.len(), cert.nodes(),
        cert.theorem.map_or_else(|| "none".to_owned(), |id| id.to_string()),
    )
}

fn read(path: &str) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|e| format!("{path}: {e}"))
}

fn check_existing(path: &str, bytes: &[u8]) -> Result<(), String> {
    let meta = match fs::symlink_metadata(path) {
        Ok(meta) => meta,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(format!("{path}: {e}")),
    };
    #[cfg(unix)]
    if std::os::unix::fs::MetadataExt::nlink(&meta) > 1 {
        return Err(format!("{path}: refusing to overwrite a hardlink"));
    }
    // There is no input path for a built-in kernel. Preserve arbitrary source
    // files even when they have an output suffix such as .c or .h.
    if !meta.is_file() || (meta.len() != 0 &&
        (meta.len() != bytes.len() as u64 || read(path)? != bytes)) {
        return Err(format!("{path}: refusing to overwrite an existing file"));
    }
    Ok(())
}

pub fn build(args: &[&str]) -> Result<(), String> {
    let [name, flags @ ..] = args else {
        return Err(help::hint("build", "missing kernel name"));
    };
    let k = kernel(name)?;
    let opts = parse(flags, false)?;
    let Some(obj) = opts.obj else { return Err(help::hint("build", "missing --obj")) };
    // Kernel::compile checks the generated wire with the reference replay.
    let (module, cert) = k.compile()?;
    let record = manifest(&cert);
    let proof = opts.cert.map(|path| format!("{path}.k1w"));
    let mut targets = HashSet::default();
    let mut staged = Vec::new();
    for (path, bytes) in [
        (opts.header, module.header.as_bytes()),
        (opts.c, module.implementation.as_bytes()),
        (opts.cert, record.as_bytes()),
        (proof.as_deref(), cert.declaration_wire.as_slice()),
        (Some(obj), cert.object.as_slice()),
    ] {
        if let Some(out) = path {
            check_target(out, &mut targets)?;
            check_existing(out, bytes)?;
            staged.push(Stage::write(out, bytes)?);
        }
    }
    publish(staged)?;
    println!("wrote {obj} (export {})", cert.symbol);
    Ok(())
}

pub fn verify(args: &[&str]) -> Result<(), String> {
    let opts = parse(args, true)?;
    let (Some(path), Some(obj), Some(c)) = (opts.cert, opts.obj, opts.c) else {
        return Err(help::hint("verify-cert", "expected --cert, --obj and --emit-c"));
    };
    let record = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let name = record.lines().nth(1).and_then(|line| line.strip_prefix("kernel="))
        .ok_or_else(|| format!("{path}: invalid certificate"))?;
    // Recompute SHA-256 and nm -u on a fresh build, then require byte identity
    // with both external artifacts. Never pass user-supplied paths to binutils.
    let (_, cert) = kernel(name)?.rebuild()?;
    check_artifacts(&cert, &record, path, obj, c, opts.oracle)?;
    let coverage = "rip-driven";
    let theorem = cert.theorem.map_or_else(|| "null".to_owned(), |id| id.to_string());
    if opts.json {
        println!(
            r#"{{"verified":true,"kernel":"{}","symbol":"{}","c_sha256":"{}","object_sha256":"{}","text_sha256":"{}","nodes":{},"axioms":0,"theorem":{},"coverage":"{coverage}","undefined_symbols":[]}}"#,
            cert.kernel.name(), cert.symbol, cert.c_sha256, cert.object_sha256, cert.text_sha256, cert.nodes(), theorem,
        );
    } else {
        println!("verified {} ({}), K1 replayed ({coverage}, theorem {theorem}), C, .text and object SHA-256 match, no undefined symbols",
            cert.kernel.name(), cert.symbol);
    }
    Ok(())
}

fn check_artifacts(cert: &CompileCert, record: &str, path: &str, obj: &str, c: &str, oracle: bool) -> Result<(), String> {
    if record != manifest(cert) {
        return Err(format!("{path}: certificate mismatch"));
    }
    if read(c)? != cert.implementation.as_bytes() {
        return Err(format!("{c}: C source mismatch"));
    }
    if read(obj)? != cert.object {
        return Err(format!("{obj}: object mismatch"));
    }
    let bytes = read(&format!("{path}.k1w"))?;
    if oracle {
        return cert.replay_wire(&bytes);
    }
    cert.check_wire_identity(&bytes)?;
    arena_replay(&bytes)
}

fn arena_replay(bytes: &[u8]) -> Result<(), String> {
    let (_, axioms) = k1_arena::replay_with_interning(bytes, heather_k1::wire::Limits::default(), true)
        .map_err(|e| format!("arena replay: {e:?}"))?;
    if axioms != 0 {
        return Err("axiom in certificate".into());
    }
    Ok(())
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;
    use heather_k1::{Decl, Node, wire};

    #[test]
    #[ignore = "needs GCC 14.2.0; goes with the C path"]
    fn reject_tampering_on_disk_for_every_export() {
        let dir = std::env::temp_dir().join(format!("owned-artifacts-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let file = |name| dir.join(name).to_str().unwrap().to_owned();
        let (obj, c, path, proof) = (file("k.o"), file("k.c"), file("k.cert"), file("k.cert.k1w"));
        let mut other = ALL.last().unwrap().compile().unwrap().1;
        for k in ALL {
            let cert = k.compile().unwrap().1;
            fs::write(&c, &cert.implementation).unwrap();
            fs::write(&obj, &cert.object).unwrap();
            fs::write(&proof, &cert.declaration_wire).unwrap();
            fs::write(&path, manifest(&cert)).unwrap();
            let check = || {
                let record = fs::read_to_string(&path).unwrap();
                let run = |oracle| check_artifacts(&cert, &record, &path, &obj, &c, oracle);
                let result = run(false);
                assert_eq!(result, run(true), "{k:?}");
                result
            };
            check().unwrap();
            let start = cert.object.windows(cert.text.len()).position(|w| w == cert.text).unwrap();
            // Flip the low bit in turn at every .text offset, including
            // prefixes, ModR/M, SIB, displacements, immediates and padding.
            let mut bad = cert.object.clone();
            for i in start..start + cert.text.len() {
                bad[i] ^= 1;
                fs::write(&obj, &bad).unwrap();
                assert!(check().unwrap_err().contains("object mismatch"), "{k:?} {i}");
                bad[i] ^= 1;
            }
            fs::write(&obj, &other.object).unwrap();
            assert!(check().unwrap_err().contains("object mismatch"));
            fs::write(&obj, &cert.object).unwrap();
            let mut corrupt = cert.declaration_wire.clone();
            corrupt[0] ^= 1;
            let mut decls = wire::decode(&cert.declaration_wire).unwrap();
            let Some(Decl::Def { body, .. }) = decls.last_mut() else { panic!() };
            *body = Node::Zero.expr();
            let invalid = wire::encode(&decls).unwrap();
            for bytes in [&invalid, &corrupt] {
                assert!(arena_replay(bytes).is_err());
                assert!(wire::replay(bytes, wire::Limits::default()).is_err());
            }
            for bytes in [&other.declaration_wire, &corrupt, &invalid] {
                fs::write(&proof, bytes).unwrap();
                assert!(check().unwrap_err().contains("proof mismatch"));
            }
            other = cert;
        }
        fs::remove_dir_all(dir).unwrap();
    }
}
