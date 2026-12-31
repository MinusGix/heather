//! `heather replay`: check a wire file with a kernel alone.
use super::ms;
use heather_k1::{Error, wire};
use heather_k1_modules::reference;
use std::{fs, time::Instant};

// Read the K1 v2 header for diagnostics only, after the kernel has rejected the file.
// A declared node count is never a reason to grant a larger budget automatically.
fn wire_error(bytes: &[u8], max_nodes: u32) -> String {
    if let Some(word) = bytes.strip_prefix(b"K1\0\x02").and_then(|rest| rest.first_chunk()) {
        let nodes = u32::from_le_bytes(*word);
        if nodes > max_nodes {
            return format!("wire header declares {nodes} nodes (limit {max_nodes}, set with --max-nodes)");
        }
    }
    "malformed wire data or size limit exceeded".into()
}

pub fn run(
    path: &str, limits: wire::Limits, arena: bool, partial: bool, allow_axioms: bool, json: bool, start: Instant,
) -> Result<(), String> {
    let bytes = fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    let failed = |e: Error, at: &str| {
        let reason = match e {
            Error::Fuel => format!("fuel exhausted (limit {})", limits.fuel),
            Error::Depth => "depth limit exceeded".into(),
            Error::Wire => wire_error(&bytes, limits.nodes),
            _ => format!("kernel rejected declaration: {e:?}"),
        };
        format!("{path}: replay failed{at}: {reason}")
    };
    let (entries, axioms, unfinished, dependent) = if arena {
        // Share intermediate terms during conversion too. Wave 4 otherwise exhausts default fuel.
        let (n, axioms) = k1_arena::replay_with_interning(&bytes, limits, true).map_err(|e| failed(e, ""))?;
        (n, axioms, vec![], vec![])
    } else {
        let decls = wire::decode_within(&bytes, limits).map_err(|e| failed(e, ""))?;
        let r = reference(&decls, limits.fuel).map_err(|(i, e)| failed(e, &format!(" at declaration {}", i + 1)))?;
        (r.entries, r.axioms, r.unfinished, r.dependent)
    };
    if json {
        let mode = if arena { "arena" } else { "ref" };
        println!(
            r#"{{"entries":{entries},"axioms":{axioms},"elapsed_ms":{:.3},"unfinished":{unfinished:?},"dependent":{dependent:?},"mode":"{mode}"}}"#,
            ms(start)
        );
    } else {
        println!("{path}: replayed {entries} entries ({:.2} ms)", ms(start));
        if axioms > 0 {
            println!("axioms: {axioms}");
        }
        for (what, ids) in [("not independently checked (limit reached)", &unfinished),
            ("checked, but resting on those", &dependent)] {
            if !ids.is_empty() {
                let more = if ids.len() > 20 { ", ..." } else { "" };
                let ids: Vec<_> = ids.iter().take(20).map(u32::to_string).collect();
                println!("{what}: entries {}{more}", ids.join(", "));
            }
        }
    }
    if !allow_axioms && axioms > 0 {
        return Err(format!(
            "{path}: replay found {axioms} {}. Pass --allow-axioms to accept axioms",
            if axioms == 1 { "axiom" } else { "axioms" }
        ));
    }
    if !unfinished.is_empty() && !partial {
        return Err(format!(
            "{path}: replay incomplete: {} declarations reached the limit (fuel {} each). Raise --fuel, or pass --partial to accept this",
            unfinished.len(), limits.fuel
        ));
    }
    Ok(())
}
