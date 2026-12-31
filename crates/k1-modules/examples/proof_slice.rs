//! Replay one theorem from a large linked proof. Build this example before
//! running it. From the checkout root, supply FILE.hthr FULL.k1 to print the
//! original slots, or add a new output directory and one or more declarations.
//! Always replay the resulting proof.k1 in the kernel. Matching the slot map
//! and the serialization alone does not check types.
use heather_k1::{Decl, Error, wire};
use heather_k1_modules::{Linked, build_files, files};
use std::{collections::BTreeSet, env, fs, io, path::Path, process::ExitCode};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// Slot counts as in `nominal::layout`. Keep the entire block when a
/// constructor, projection, recursor or family is used.
fn width(d: &Decl) -> usize {
    match d {
        Decl::IndBlock(b) if b.eta => 2 + b.members[0].ctors[0].fields.len(),
        Decl::IndBlock(b) => b.members.iter().map(|m| 2 + m.ctors.len()).sum(),
        Decl::CoInd(b) => 2 + b.fields.len(),
        _ => 1,
    }
}

fn select(linked: &Linked, names: &[String]) -> Result<Vec<usize>> {
    let mut roots = vec![];
    for name in names {
        let mut matches = linked.symbols.iter().enumerate().filter(|(_, s)| &s.name == name);
        let Some((i, _)) = matches.next() else { return Err(format!("no declaration named {name}").into()) };
        if matches.next().is_some() { return Err(format!("ambiguous declaration {name}").into()) }
        roots.push(i);
    }
    Ok(roots)
}

/// Use the wire encoder to visit *all* global references, including those
/// inside types and opaque proofs. Numbers internal to a block do not move.
fn extract(decls: &[Decl], slots: usize, roots: &[usize]) -> Result<(Vec<u8>, Vec<u32>)> {
    if roots.is_empty() { return Err("select at least one declaration".into()) }
    let mut first = vec![];
    let mut owner = vec![];
    for (i, d) in decls.iter().enumerate() {
        first.push(owner.len());
        owner.extend(std::iter::repeat_n(i, width(d)));
    }
    if owner.len() != slots { return Err("unexpected slot count".into()) }
    let mut pending = roots.to_vec();
    let mut selected = BTreeSet::new();
    while let Some(slot) = pending.pop() {
        let i = *owner.get(slot).ok_or("unknown slot")?;
        if !selected.insert(i) { continue }
        if matches!(decls[i], Decl::Axiom { .. }) {
            return Err(format!("depends on axiom in original slot {slot}").into())
        }
        wire::encode_remapped(&decls[i..=i], &mut |id| {
            pending.push(id as usize);
            Ok(id)
        }).map_err(|e| format!("reading references in slot {slot} failed with {e:?}"))?;
    }

    // Preserve relative order, including that of mutually recursive families.
    let mut kept = vec![];
    let mut new = vec![None; slots];
    let mut old = vec![];
    for i in selected {
        let d = &decls[i];
        for j in first[i]..first[i] + width(d) {
            *new.get_mut(j).ok_or("unknown original slot")? = Some(u32::try_from(old.len())?);
            old.push(u32::try_from(j)?);
        }
        kept.push(d.clone());
    }
    let compact = wire::encode_remapped(&kept, &mut |id| new[id as usize].ok_or(Error::Unknown(id)))
        .map_err(|e| format!("incomplete dependency map {e:?}"))?;

    // As an independent consistency check, put the numbers back on decoded
    // terms. The chosen subsequence must then encode identically.
    let limits = wire::Limits { nodes: 8_000_000, elements: 16_000_000, offsets: 8_000_000, ..wire::Limits::default() };
    let decoded = wire::decode_within(&compact, limits).map_err(|e| format!("decoding slice failed with {e:?}"))?;
    let restored = wire::encode_remapped(&decoded, &mut |id| old.get(id as usize).copied().ok_or(Error::Unknown(id)))
        .map_err(|e| format!("restoring original slots failed with {e:?}"))?;
    if wire::encode(&kept).as_ref() != Ok(&restored) { return Err("round trip changed the selected declarations".into()) }
    Ok((compact, old))
}

fn run() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [source, wire_path, extra @ ..] = &args[..] else {
        return Err("expected FILE.hthr FULL.k1 [NEW_DIR DECLARATION...]".into())
    };
    let roots = files::Roots::new(Path::new("."), &Ok("lib".into()))?;
    let sources = files::discover_all(&[Path::new(source)], roots)?;
    let build = build_files(Path::new("target/k1-cache"), &sources)?;
    let linked = build.link(sources.iter().map(|f| f.name.as_str()))?;
    let full = wire::encode(&linked.decls).map_err(|e| format!("encoding full proof failed with {e:?}"))?;
    if full != fs::read(wire_path)? { return Err("relinked proof differs from supplied wire".into()) }

    let Some((out, names)) = extra.split_first() else {
        use io::Write;
        let mut table = io::BufWriter::new(io::stdout().lock());
        for (i, s) in linked.symbols.iter().enumerate() { writeln!(table, "{i}\t{}\t{}", s.module, s.name)? }
        table.flush()?;
        return Ok(())
    };
    let roots = select(&linked, names)?;
    let (compact, original) = extract(&linked.decls, linked.symbols.len(), &roots)?;
    let out = Path::new(out);
    fs::create_dir(out)?;
    let mut table = String::from("slot\toriginal\tmodule\tdeclaration\n");
    for (i, &id) in original.iter().enumerate() {
        let s = linked.symbols[id as usize];
        table.push_str(&format!("{i}\t{id}\t{}\t{}\n", s.module, s.name));
    }
    fs::write(out.join("slots.tsv"), table)?;
    fs::write(out.join("proof.k1"), compact)?;
    println!("Selected {} of {} slots. Replay {} to check the proof.", original.len(), linked.symbols.len(),
        out.join("proof.k1").display());
    Ok(())
}

fn main() -> ExitCode {
    heather_k1::nesting::deep(|| match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => { eprintln!("{error}"); ExitCode::FAILURE }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use heather_k1::{CoIndDecl, FieldDecl, LevelExpr, Node};
    use heather_k1_modules::Symbol;

    fn value(body: Node) -> Decl {
        Decl::Def { univ_params: 0, ty: Node::Nat.expr(), body: body.expr(), reducible: false }
    }

    #[test]
    fn opaque_chain_keeps_its_dependencies_once_and_drops_a_gap() {
        let ds = [value(Node::Zero), value(Node::Zero), value(Node::Const(0, vec![])),
            value(Node::Const(2, vec![]))];
        let (proof, map) = extract(&ds, 4, &[3, 2, 3]).unwrap();
        assert_eq!(map, [0, 2, 3]);
        assert_eq!(wire::decode(&proof).unwrap().last(), Some(&value(Node::Const(1, vec![]))));
        wire::replay(&proof, wire::Limits::default()).unwrap();
    }

    #[test]
    fn a_projection_brings_the_block_and_its_field_type() {
        let ds = [value(Node::Zero),
            Decl::Def { univ_params: 0, ty: Node::Sort(LevelExpr::zero()).expr(), body: Node::Nat.expr(), reducible: true },
            Decl::CoInd(CoIndDecl { univ_params: 0, params: vec![], indices: vec![], sort: LevelExpr::zero(),
                fields: vec![FieldDecl::Plain(Node::Const(1, vec![]).expr())] })];
        let (proof, map) = extract(&ds, 5, &[3]).unwrap();
        assert_eq!(map, [1, 2, 3, 4]);
        wire::replay(&proof, wire::Limits::default()).unwrap();
    }

    #[test]
    fn no_axioms_or_unknown_slots() {
        let ds = [Decl::Axiom { univ_params: 0, ty: Node::Nat.expr() }, value(Node::Const(0, vec![]))];
        let error = |slots, roots: &[usize]| extract(&ds, slots, roots).unwrap_err().to_string();
        assert_eq!(error(2, &[]), "select at least one declaration");
        assert_eq!(error(2, &[1]), "depends on axiom in original slot 0");
        assert_eq!(error(2, &[2]), "unknown slot");
        assert_eq!(error(3, &[1]), "unexpected slot count");
    }

    #[test]
    fn missing_or_ambiguous_name() {
        let linked = Linked { symbols: vec![Symbol::new("one", "x"), Symbol::new("two", "x")], decls: vec![] };
        let error = |name: &str| select(&linked, &[name.to_owned()]).unwrap_err().to_string();
        assert_eq!(error("x"), "ambiguous declaration x");
        assert_eq!(error("y"), "no declaration named y");
    }
}
