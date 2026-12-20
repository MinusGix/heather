//! Typed generator requests shared with the module schema reader.
use super::*;
use heather_k1_derive as builder;

#[derive(Debug)]
pub struct Request {
    pub target: String,
    pub kind: &'static str,
}

impl Request {
    pub fn name(&self) -> String { format!("{}::{}", self.target, self.kind) }
}

pub fn request(ast: &s::Ast<'_>, root: s::DeclId) -> Result<Option<Request>> {
    let Item::Axiom(h, t) = &ast[root].kind.item else { return Ok(None) };
    if !ast.syntax.iter().any(|form| matches!(form,
        s::Surface::Generate(id) | s::Surface::GeneratorCall(id) if *id == root))
    { return Ok(None) }
    let kind = match ast[h.name.kind] {
        "decidable_eq" => "decidable_eq",
        "ext" => "ext",
        _ => return Err("unknown generator".into()),
    };
    let X::Path(path) = &ast[strip_wrappers(ast, *t)].kind else {
        return Err("expected one inductive name".into())
    };
    let target = path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
    Ok(Some(Request { target, kind }))
}

// Keep the builder's normalized u64 in little-endian form in the fixed-size row.
pub fn payload(block: &k::IndBlock) -> Result<[u8; 32]> {
    let mut hash = [0; 32];
    hash[..8].copy_from_slice(&builder::target_type_hash(block).map_err(error)?.to_le_bytes());
    Ok(hash)
}

fn error(e: builder::Error) -> Box<Error> {
    let detail = format!(" ({e:?})");
    let large = matches!(e, builder::Error::TooLarge);
    let mut err = match e {
        builder::Error::Kernel(k) => Error::kernel(k, "derivation failed"),
        _ => Box::new(Error::from("derivation failed")),
    };
    err.resource |= large;
    err.message.push_str(&detail);
    err
}

// Keep arena roots until a generator needs the reference kernel. Replay each
// accepted declaration once, including implicit helpers and earlier derives.
#[derive(Default)]
pub(super) struct Prefix {
    pub(super) pending: Vec<Checked>,
    env: k::Env,
    blocks: HashMap<u32, k::IndBlock>,
}

impl Module {
    fn sync_prefix(&mut self) -> Result<()> {
        let start = self.derivations.env.len();
        let ds = self.reference_batch(start, &self.derivations.pending)
            .map_err(|e| error(e.into()))?;
        for (i, d) in ds.into_iter().enumerate() {
            let ids = self.derivations.env.add(&d, 100_000_000).map_err(|e| {
                self.derivations.pending.drain(..i);
                error(e.into())
            })?;
            if let k::Decl::IndBlock(block) = d {
                self.derivations.blocks.insert(ids.start, block);
            }
        }
        self.derivations.pending.clear();
        Ok(())
    }

    pub(super) fn generate(&mut self, mut req: Request, accept: &mut impl FnMut(Checked)) -> Result<()> {
        let target = self.lookup(&req.target).ok_or("unknown derivation target")?;
        req.target = self.families.get(&target).ok_or("expected inductive target")?.owner.clone();
        let name = req.name();
        ensure(self.names.get(&name).is_none(), "duplicate generated name")?;
        self.sync_prefix()?;
        let prefix = &self.derivations;
        let block = prefix.blocks.get(&target).ok_or("expected single inductive family")?;
        let payload_hash = payload(block)?;
        let d = if req.kind == "ext" {
            builder::derive_ext(&prefix.env, target)
        } else {
            builder::derive_decidable_eq(&prefix.env, target)
        }.map_err(error)?;
        let k::Decl::Def { univ_params, .. } = d else { return Err("expected derived definition".into()) };
        let cp = self.db.checkpoint();
        let decl = match omega::term(&mut self.db, &d) {
            Ok(term) => term,
            Err(e) => {
                self.db.rewind(cp).map_err(|e| error(e.into()))?;
                return Err(error(e.into()))
            }
        };
        let id = self.db.add_checked(cp, univ_params, decl, GAS).map_err(|e| error(e.into()))?;
        self.record_params(id..id + 1, univ_params);
        self.count = id as usize + 1;
        if let Decl::Def(_, body) = decl {
            self.definitions.resize(id as usize, None);
            self.definitions.push(Some(body));
        }
        self.register(&name, id, vec![]);
        self.delta.entries.push(registry::RegistryRow {
            table: format!("derive::{}", req.kind), head: req.target,
            decl_id: id, priority: 0, payload_hash,
        });
        accept(Checked::Term(CheckedTerm { decl, univ_params }));
        Ok(())
    }
}
